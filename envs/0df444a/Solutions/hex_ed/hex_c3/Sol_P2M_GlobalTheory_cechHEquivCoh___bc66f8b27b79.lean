-- Prove2me | solution 1 for P2M_GlobalTheory_cechHEquivCoh___bc66f8b27b79
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:46:14.075096+00:00
-- url     : https://prove2.me/submissions/90d19fca-0270-4b39-a41d-49f0861d202f

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Theorems.hex_88.hex_af.Thm_P2M_GlobalTheory_cechHEquivCohOn___93c7f0989749


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}} {ι : Type} {V : X.Opens} {U : ι → X.Opens}
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] [LinearOrder ι] [Finite ι]
  (hc : ⨆ i, U i = ⊤) (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (⨅ i ∈ s, U i))
namespace GlobalTheory
theorem _root_.solution {S : ShortComplex X.Modules} (hS : S.ShortExact) [S.X₁.IsQuasicoherent]
    [S.X₃.IsQuasicoherent] (h : (S.map (cechModulesFunctor R ⊤ U)).ShortExact) (n : ℕ)
    (x : cechH R S.X₃ ⊤ U n) :
    cechHEquivCoh R hc hU S.X₁ (n + 1) ((h.δ n (n + 1) rfl).hom x) =
      cohOn.δ R hS ⊤ n (cechHEquivCoh R hc hU S.X₃ n x) :=
  cechHEquivCohOn_δ R hc.ge hS _ _ n x
end GlobalTheory
