-- Prove2me | Theorems.hex_45.hex_dc.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_coef_d__29605fbc2b5a
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_coef_d__29605fbc2b5a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:16:29.68601+00:00
-- url     : https://prove2.me/theorems/45dc283c-40b0-5e38-8e37-66461a3c1f97
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS TRGap coef d  29605fbc2b5a: P2 M Reciprocity Theory Chart Restriction DS TRGap coef d  29605fbc2b5a
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS TRGap coef d  29605fbc2b5a construction uses the P2 M Reciprocity Theory Chart Restriction DS TRGap coef d  29605fbc2b5a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdPhysApplySingle.lean#L90-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdPhysApplySingle.lean#L90-L126

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_9e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysApplySingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_coef_d__29605fbc2b5a {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) (c d : Fin n) (x : Fin n × Fin n) :
    ∑ i ∈ plusIdx ε, ∑ a ∈ minusIdx ε, (k * Matrix.single i a (1 : ℂ) * kᴴ : Matrix (Fin n) (Fin n) ℂ) c d * star (adMat ε k x (i, a)) =
      if x = (c, d) ∧ ε c = true ∧ ε d = false then 1 else 0 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«TRGap».«coef_d'» := P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_coef_d__29605fbc2b5a
