-- Prove2me | Theorems.hex_21.hex_b9.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_HH_term_b591875cfc70
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rowsT_HH_term_b591875cfc70
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:00:31.189046+00:00
-- url     : https://prove2.me/theorems/21b91534-b256-5bc2-864b-399687e1c36e
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows T HH term b591875cfc70: P2 M Formalism Main Notions Bridge Lemma  rows T HH term b591875cfc70
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows T HH term b591875cfc70 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows T HH term b591875cfc70 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L750-L762
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L750-L762

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
include Y

theorem P2M_Formalism_MainNotions_BridgeLemma__rowsT_HH_term_b591875cfc70 {C' Cl Cg cb Cu cT CT C0 A CH : ℝ} (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hHH : VanishingOnXAndXPlus.HerrCocycleExtensionClass D large₂ u u' C' Cl Cg cb Cu cT CT C0 A CH) (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0)
    (hrel : D.s.relevant t) :
    NT D u ≤ HHZ D large₂.sc.b CH (termGramMatrix X t) ∧
    ∏ τ, max 1 (Gz D (Tu D u) (Tu D u') (termGramMatrix X t) τ) ≤ HHZ D large₂.sc.b CH (termGramMatrix X t) ∧
    ∏ τ, max 1 (Gz D (Tu D u) (Tu D u') (termGramMatrix X t) τ)⁻¹ ≤ HHZ D large₂.sc.b CH (termGramMatrix X t) ∧
    ∃ Z : GramM D, ZEquiv (termGramMatrix X t) Z ∧
      ∀ (j : ℕ) (I J : Fin j ↪o Fin (D.R.rS + 1)), (Z.submatrix I J).det ≠ 0 →
        ∏ τ, max 1 (UnitaryVolumeMass.absMinor D Z I J τ) ≤ HHZ D large₂.sc.b CH (termGramMatrix X t) ∧
        ∏ τ, max 1 (UnitaryVolumeMass.absMinor D Z I J τ)⁻¹ ≤ HHZ D large₂.sc.b CH (termGramMatrix X t) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rowsT_HH_term» := P2M_Formalism_MainNotions_BridgeLemma__rowsT_HH_term_b591875cfc70
