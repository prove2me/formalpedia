-- Prove2me | Theorems.hex_46.hex_a5.Thm_P2M_GlobalTheory_HodgeCoh_omegaTrace_comp_omegaPull___4f0f80c80e67
-- name    : P2M_GlobalTheory_HodgeCoh_omegaTrace_comp_omegaPull___4f0f80c80e67
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:08:45.061153+00:00
-- url     : https://prove2.me/theorems/46a5cf12-6b57-5da2-9816-859ef87aee47
-- title:
--   P2 M Global Theory Hodge Coh omega Trace comp omega Pull   4f0f80c80e67: P2 M Global Theory Hodge Coh omega Trace comp omega Pull   4f0f80c80e67
-- statement:
--   The P2 M Global Theory Hodge Coh omega Trace comp omega Pull   4f0f80c80e67 construction uses the P2 M Global Theory Hodge Coh omega Trace comp omega Pull   4f0f80c80e67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L256-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L256-L275

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh

theorem P2M_GlobalTheory_HodgeCoh_omegaTrace_comp_omegaPull___4f0f80c80e67 {k : Type} [CommRing k] {X X' : Scheme.{0}} {s : X ⟶ Sp k}
    {s' : X' ⟶ Sp k} {f : X' ⟶ X} [IsFinite f] [Etale f] (hf : f ≫ s = s') (V : X.Opens)
    (hg : f ∣_ V ≫ V.ι ≫ s = (f ⁻¹ᵁ V).ι ≫ s') (j : ℕ) :
    omegaTrace hf j ≫ omegaPull (f := V.ι) (s' := V.ι ≫ s) rfl j =
      pushRestrict s' f V j ≫ (Scheme.Modules.pushforward V.ι).map (omegaTrace hg j) := by sorry

alias «GlobalTheory».«HodgeCoh».«omegaTrace_comp_omegaPull_ι» := P2M_GlobalTheory_HodgeCoh_omegaTrace_comp_omegaPull___4f0f80c80e67
