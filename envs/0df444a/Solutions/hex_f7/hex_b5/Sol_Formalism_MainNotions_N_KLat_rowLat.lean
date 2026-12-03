-- Prove2me | solution 1 for Formalism.MainNotions.N.KLat.rowLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:47:18.070062+00:00
-- url     : https://prove2.me/submissions/f0b38478-4de9-4c0b-82d8-2882d0001df5

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Theorems.hex_9d.hex_6a.Thm_Formalism_MainNotions_N_KLat_vD_equiv
import Theorems.hex_8c.hex_6c.Thm_Formalism_MainNotions_N_KLat_gam_eq
import Theorems.hex_54.hex_22.Thm_Formalism_MainNotions_N_KLat_realLat_Dat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
  [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
  {X' d : Type} [Fintype d] [DecidableEq d] {R' : Subalgebra O (X' → Matrix d d (FractionRing O))}
  {Tc : Type} [CommRing Tc] [Algebra Tc R']
  {Ek Ω : Type} [Field Ek] [Field Ω] [Algebra Ek Ω]
  (r : (Ω ≃ₐ[Ek] Ω) →* R') (χ : (Ω ≃ₐ[Ek] Ω) →* Tcˣ) {t : ℕ} (bl : d → Fin (t + 1))
  (ρk : ∀ k : Fin (t + 1), R' →ₐ[O] Matrix {a // bl a = k} {a // bl a = k} O)
  (ε : (Ω ≃ₐ[Ek] Ω) →* Oˣ) (Aw : ℕ → ValuationSubring Ω)
  (hK : ContinuousMul (FractionRing O)) (hε : Continuous fun g => ((ε g : Oˣ) : O))
  (hM : ∀ a b, Continuous fun g => M0 r χ bl ρk g a b)
namespace Formalism.MainNotions.N.KLat
theorem _root_.solution (ℓ : ℕ) (hO : PadicCoeff ℓ O) (hF : FracTop O) (w : ℕ) :
    (∀ g : decs Ek Aw w, (Dat r χ bl ρk ε Aw hK hε hM w).ε g = ε g) ∧
    RealLat (Dat r χ bl ρk ε Aw hK hε hM w) ∧
    (∀ (g : decs Ek Aw w) (y : {a // bl a = 0} → O),
      vD r χ bl ρk ε Aw hK hε hM w (rho2 r χ bl ρk ε g y) =
        (Dat r χ bl ρk ε Aw hK hε hM w).ρTl' g (vD r χ bl ρk ε Aw hK hε hM w y)) ∧
    (∀ (y : {a // bl a = 0} → O) (m : blockRestrictedRepresentationType bl ρk 0),
      gam bl ρk y m = pairKO (Dat r χ bl ρk ε Aw hK hε hM w).bT (Dat r χ bl ρk ε Aw hK hε hM w).T
        (uD r χ bl ρk ε Aw hK hε hM w m) (vD r χ bl ρk ε Aw hK hε hM w y)) := by
  exact ⟨fun g => rfl, realLat_Dat r χ bl ρk ε Aw hK hε hM ℓ hO hF w,
    fun g y => vD_equiv r χ bl ρk ε Aw hK hε hM w g y, fun y m => gam_eq r χ bl ρk ε Aw hK hε hM w y m⟩
end Formalism.MainNotions.N.KLat
