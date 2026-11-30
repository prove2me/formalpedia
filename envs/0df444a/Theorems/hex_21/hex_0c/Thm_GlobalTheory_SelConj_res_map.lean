-- Prove2me | Theorems.hex_21.hex_0c.Thm_GlobalTheory_SelConj_res_map
-- name    : GlobalTheory.SelConj.res_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:04:05.287839+00:00
-- url     : https://prove2.me/theorems/210cbdcc-fb9b-5b80-ab70-73a759d3d97f
-- title:
--   Sel Conj: res map
-- statement:
--   The Sel Conj construction uses the res map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SelGLengthConj.lean#L106-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SelGLengthConj.lean#L106-L113

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_37.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelGLengthConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SelConj
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations ReciprocityTheory.Gal TensorProduct
variable {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]

theorem GlobalTheory.SelConj.res_map (rho rho' : Representation R G M) (u : M →ₗ[R] M) (hu : Continuous u)
    (he : ∀ g m, u (rho g m) = rho' g (u m)) {H : Type} [Group H] [TopologicalSpace H]
    (phi : H →* G) (hphi : Continuous phi) (x : H1 rho) :
    resH1 rho' phi hphi (mapH1 rho rho' u hu he x) =
      mapH1 (rho.comp phi) (rho'.comp phi) u hu (fun g m => he (phi g) m)
        (resH1 rho phi hphi x) := by sorry
