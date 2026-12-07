-- Prove2me | solution 2 for GlobalTheory.StringDecomp.charpoly_listRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:06.383842+00:00
-- url     : https://prove2.me/submissions/d772f5f1-5a9a-4814-83c1-982470a2376c

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
import Theorems.hex_91.hex_02.Thm_P2M_GlobalTheory_StringDecomp_charpoly_sumRep__dbfe09cf1374
import Theorems.hex_78.hex_92.Thm_P2M_GlobalTheory_StringDecomp_charpoly_zero__e799215b9cf6
import Theorems.hex_dd.hex_4c.Thm_GlobalTheory_StringDecomp_charpoly_strRep
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
variable {Γ : Type} [Group Γ] {K : Type} [Field K]
namespace GlobalTheory.StringDecomp
theorem _root_.solution [CharZero K] {CG : ℕ → Type} (Rp : ∀ p : Part CG, Γ →* GL (Fin p.a) K)
    (e : Γ →* Kˣ) (g : Γ) : ∀ L : List (Part CG),
    ((listRep Rp e L g : GL _ K) : Matrix (Fin (rkL L)) (Fin (rkL L)) K).charpoly =
      (L.map fun p => ∏ j ∈ Finset.range p.d,
        ((Rp p g : GL _ K) : Matrix (Fin p.a) (Fin p.a) K).charpoly.scaleRoots ((e g : K) ^ j)).prod
  | [] => by rw [List.map_nil, List.prod_nil]; exact charpoly_zero' rfl _
  | p :: L => by
    show ((sumRep (strRep (Rp p) e p.d) (listRep Rp e L) g : GL _ K) :
      Matrix (Fin (p.a * p.d + rkL L)) (Fin (p.a * p.d + rkL L)) K).charpoly = _
    rw [charpoly_sumRep', charpoly_strRep, solution Rp e g L, List.map_cons, List.prod_cons]
end GlobalTheory.StringDecomp
