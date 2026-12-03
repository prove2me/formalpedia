-- Prove2me | solution 1 for Formalism.MainNotions.N.KLat.heD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:43:10.64661+00:00
-- url     : https://prove2.me/submissions/28a0ff6a-0789-4e64-ba3f-d8df64e6a213

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Theorems.hex_9d.hex_6a.Thm_Formalism_MainNotions_N_KLat_vD_equiv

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
theorem _root_.solution {T₁ : Type} [AddCommGroup T₁] [Module O T₁] (ρ₁ : Representation O (Ω ≃ₐ[Ek] Ω) T₁)
    (π : T₁ →ₗ[O] ({a // bl a = 0} → O)) (hπe : ∀ g x, π (ρ₁ g x) = rho2 r χ bl ρk ε g (π x))
    (w : ℕ) (g : decs Ek Aw w) (x : T₁) :
    vD r χ bl ρk ε Aw hK hε hM w (π (resRep ρ₁ (decs Ek Aw w) g x)) =
      (Dat r χ bl ρk ε Aw hK hε hM w).ρTl' g (vD r χ bl ρk ε Aw hK hε hM w (π x)) := by
  have h : π (resRep ρ₁ (decs Ek Aw w) g x) = rho2 r χ bl ρk ε g (π x) := hπe g x
  rw [h]
  exact vD_equiv r χ bl ρk ε Aw hK hε hM w g (π x)
end Formalism.MainNotions.N.KLat
