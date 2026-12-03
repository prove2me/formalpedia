-- Prove2me | Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
-- name    : GlobalTheory.coh.sigmaEquiv_lof
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:30:13.48325+00:00
-- url     : https://prove2.me/theorems/45099496-20e7-58c0-ad00-c0c53f831c89
-- title:
--   coh: sigma Equiv lof
-- statement:
--   The coh construction uses the sigma Equiv lof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L243-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L243-L247

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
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
open DirectSum
variable {X : Scheme.{u}} {κ : Type w} [DecidableEq κ] {F : κ → X.Modules} {c : Cofan F}
  (hc : IsColimit c)
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] (V : X.Opens) (n : ℕ)
variable {V} [Small.{u} κ] [∀ k, (F k).IsQuasicoherent]
variable (F) [HasCoproduct F]

theorem GlobalTheory.coh.sigmaEquiv_lof {ι : Type} [Finite ι] {U : ι → X.Opens} (hcov : ⨆ i, U i = ⊤)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (⨅ i ∈ s, U i)) (k : κ) (x : coh (F k) n) :
    coh.sigmaEquiv F R n hcov hU (DirectSum.lof R κ (fun k => coh (F k) n) k x) =
      cohOn.map R (Sigma.ι F k) ⊤ n x := by sorry
