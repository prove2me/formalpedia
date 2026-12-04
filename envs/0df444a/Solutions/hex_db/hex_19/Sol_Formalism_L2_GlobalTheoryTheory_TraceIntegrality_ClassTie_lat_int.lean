-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ClassTie.lat_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:58:07.44623+00:00
-- url     : https://prove2.me/submissions/7e584792-38aa-409f-8c68-974d7f9737e4

import Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieInt
import Theorems.hex_db.hex_7f.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_pair_of_mem_dualL
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_71.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mem_intOE_of_inclE
import Theorems.hex_ec.hex_17.Thm_Formalism_L2_Herm_hT_crd
import Theorems.hex_eb.hex_36.Thm_Formalism_UG_P_csScale_glob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.UG IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
namespace ClassTie
theorem _root_.solution {hc : Formalism.BasicNotions.CMData F E} {S : Formalism.BasicNotions.HSpace E} {Lb : Submodule (𝓞 E) (Fin S.rank → E)}
    {U : Subgroup (GL (Fin S.rank) (E ⊗[F] Formalism.L2.Herm.Af F))} {cls : Type} {stab : cls → Type}
    [∀ c, Group (stab c)] {lat : cls → Submodule (𝓞 E) S.V}
    (X : Formalism.L2.Herm.ClassTie hc S Lb U stab lat) (hLb : Lb ≤ Formalism.L2.Herm.dualL hc S Lb) (c : cls)
    {x y : S.V} (hx : x ∈ lat c) (hy : y ∈ lat c) : S.hT x y ∈ (algebraMap (𝓞 E) E).range := by
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  apply mem_intOE_of_inclE F E
  have hm : ∀ a ∈ Lb, ∀ b ∈ Lb, IsIntegral ℤ (((1 : ℤ) : E) * hform (hc.sig : E →+* E) S.gram a b) := by
    intro a ha b hb
    obtain ⟨o, ho⟩ := pair_of_mem_dualL hc S Lb (hLb hb) a ha
    rw [Int.cast_one, one_mul, ← ho]
    exact RingOfIntegers.isIntegral_coe o
  have hglob : ∀ z ∈ lat c, Formalism.L2.Herm.crd S z ∈ Formalism.UG.CS.globLat (X.y c : GL (Fin S.rank) (E ⊗[F] Formalism.L2.Herm.Af F)) Lb := by
    intro z hz
    show _ ∈ latS (F := F) (FiniteAdeleRing (𝓞 F) F) _ Lb
    refine ((X.y_lat c _).1 ?_)
    exact Submodule.subset_span ⟨Formalism.L2.Herm.crd S z, ⟨z, hz, rfl⟩, rfl⟩
  have key := Formalism.UG.P.csScale_glob hc.sig S.gram Lb 1 hm (X.y c) (X.y c).2 (hglob x hx) (hglob y hy)
  rw [Int.cast_one, one_mul] at key
  rw [Formalism.L2.Herm.hT_crd hc]
  exact key
end ClassTie
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
