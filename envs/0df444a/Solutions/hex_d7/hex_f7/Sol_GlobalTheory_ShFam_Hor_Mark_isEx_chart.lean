-- Prove2me | solution 1 for GlobalTheory.ShFam.Hor.Mark.isEx_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:09:34.741122+00:00
-- url     : https://prove2.me/submissions/2a2299b5-aad7-4b77-9d63-a30d45da3484

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_ba.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodsInFrameOffBoundaryStatement
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMarkingsDifferByLevelIsometryStatement
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstantPeriodMarkingUniversalCover
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_63.hex_31.Thm_GlobalTheory_ArcUnique_IsFibre_precomp
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_64.hex_eb.Thm_GlobalTheory_HolHom_HolAt_precomp
import Theorems.hex_b2.hex_39.Thm_GlobalTheory_HolHom_holAt_of_isHolTo
import Theorems.hex_03.hex_87.Thm_GlobalTheory_HolHom_isHolTo_of_holAt
import Theorems.hex_61.hex_3c.Thm_GlobalTheory_HolHom_map_zero_eq_one
import Theorems.hex_28.hex_50.Thm_GlobalTheory_PowUnif_IsHolFamily_precomp
import Theorems.hex_c7.hex_8a.Thm_GlobalTheory_RelExp_isHolTo_of_holAt
import Theorems.hex_c0.hex_c3.Thm_GlobalTheory_UU_Lvl_precomp
import Theorems.hex_7b.hex_f1.Thm_GlobalTheory_UniformLift_map_zero_eq_one
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix CategoryTheory.Obj Topology
open GlobalTheory.HolHom Filter
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.Mark
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {σ : c.F →+* ℂ} {g : ℕ} {e : Fin g ≃ Letter Dw} {Fu : Fam Xo c σ e} {n g' r k : ℕ}
  {ch : OpenPartialHomeomorph (CxPts (genStr Z) σ) (Fin n → ℂ)} {ex : ExpMaps Z σ g'}
  {lam : (Fin n → ℂ) → Fin r → Fin g' → ℂ} {ρ : Fin g' → Fin r → ℂ}
namespace GlobalTheory.ShFam.Hor.Mark
theorem _root_.solution (h : IsExpChart ch ex) {x : CxPts (genStr Z) σ} (hx : x ∈ ch.source) : IsEx (ex x) := by
  obtain ⟨-, -, -, hadd, hol, hd⟩ := h
  refine ⟨hadd x hx, isHolTo_of_holAt isOpen_univ fun z _ => ?_, fun v hv => (hd x hx).2 v.left ⟨Over.w v, ?_⟩⟩
  · have := (holAt_of_isHolTo hol (z := (ch x, z)) ⟨ch.map_source hx, trivial⟩).precomp (k := fun z => (ch x, z))
      (by fun_prop)
    have e : ∀ x', x' = x → (fun t => (ex x' t).left) = fun t => (ex x t).left := by rintro _ rfl; rfl
    exact e _ (ch.left_inv hx) ▸ this
  · rw [hv, map_zero_eq_one (hadd x hx)]
end GlobalTheory.ShFam.Hor.Mark
