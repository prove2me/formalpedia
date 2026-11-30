-- Prove2me | Theorems.hex_24.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_rel_direct_2354fe6de55e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_rel_direct_2354fe6de55e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:16:25.439184+00:00
-- url     : https://prove2.me/theorems/24fb5210-afff-5638-b52b-096641ca183b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite rel direct 2354fe6de55e: P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite rel direct 2354fe6de55e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite rel direct 2354fe6de55e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite rel direct 2354fe6de55e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L349-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L349-L359

import Mathlib
import Definitions.hex_60.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAvoidFormFinite
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
import Definitions.hex_ce.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAvoidFormFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_rel_direct_2354fe6de55e {S : Set (MRingOver ℂ ι)} {G : MRingOver ℂ ι} {e : K → ℕ} (hG : IsMultiHomog G e)
    {N₀ M : ℕ} (hM : M ≤ N₀) (μ : (Σ k, ι k) →₀ ℕ) (hμ : bdeg μ = M • e) :
    ∃ h : MRingOver ℂ ι, IsMultiHomog h (N₀ • e) ∧ ∀ z : (Σ k, ι k) → ℂ, (∀ s ∈ S, eval z s = 0) →
      eval z (monomial μ (1 : ℂ)) * eval z G ^ N₀ = eval z h * eval z G ^ M := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AvoidFormFinite».«rel_direct» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_rel_direct_2354fe6de55e
