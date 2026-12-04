-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Stab.isom_of_mk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:28:21.514543+00:00
-- url     : https://prove2.me/submissions/ebbde5ad-239c-4e05-a794-45f646751374

import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_40.hex_22.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralClass
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Definitions.hex_8a.hex_46.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Stab
open Formalism.UG Formalism.UG.CS
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
variable [StarRing E] (σ : E →ₐ[F] E) (hσ : ∀ e, σ e = star e)
  (h : (n → E) →ₗ⋆[E] (n → E) →ₗ[E] E)
include hσ
namespace Formalism.MainNotions.Gaps.CC.Stab
theorem _root_.solution (Λ : Submodule (𝓞 E) (n → E))
    (g g' : UPts σ (Formalism.UG.gram h) (FiniteAdeleRing (𝓞 F) F))
    (hc : DoubleCoset.mk (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ) g =
      DoubleCoset.mk (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ) g') :
    ∃ u ∈ Formalism.HermitianLatticesTheory.isom h, Formalism.HermitianLatticesTheory.gmap u (globLat (g : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) Λ) =
      globLat (g' : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) Λ := by
  obtain ⟨a, ha, k, hk, rfl⟩ := (DoubleCoset.eq _ _ _ _).1 hc
  obtain ⟨γ, hγ, hγa⟩ := Subgroup.mem_subgroupOf.1 ha
  have hk' : (k : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) ∈ levelAfL σ (Formalism.UG.gram h) Λ :=
    Subgroup.mem_subgroupOf.1 hk
  refine ⟨glEquiv γ, (mem_UJ_iff σ hσ h γ).1 hγ, ?_⟩
  have hγa' : bcA γ = (a : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) := hγa
  rw [Subgroup.coe_mul, Subgroup.coe_mul, globLat_right Λ _ _ hk'.2, ← hγa', globLat_left]
end Formalism.MainNotions.Gaps.CC.Stab
