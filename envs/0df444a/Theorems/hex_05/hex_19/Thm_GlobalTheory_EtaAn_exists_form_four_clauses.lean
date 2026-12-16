-- Prove2me | Theorems.hex_05.hex_19.Thm_GlobalTheory_EtaAn_exists_form_four_clauses
-- name    : GlobalTheory.EtaAn.exists_form_four_clauses
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:35:19.902838+00:00
-- url     : https://prove2.me/theorems/05191141-cd6b-5f66-bf14-6145c7b7beff
-- title:
--   Eta An: exists form four clauses
-- statement:
--   The Eta An construction uses the exists form four clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/ExistsCuspFormFourClausesExplicitConstant.lean#L18-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/ExistsCuspFormFourClausesExplicitConstant.lean#L18-L80

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArch
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_22.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_EtaProductFormValuationBoundStatement
import Definitions.hex_a3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsProductCuspFormNeZeroArchSupNormBoundsStatement
import Definitions.hex_4f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsCuspFormFourClausesExplicitConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.EtaForm GlobalTheory.EtaAn
open GlobalTheory GlobalTheory.EtaAn

theorem GlobalTheory.EtaAn.exists_form_four_clauses (D : D7) (T : Top D) (h : LawsP T) (DF q : ℕ) (R0 P tableLineDegreeTwo : ℝ)
    (hrun : RunOK D.host.E D.R.r DF q R0 D.R.m)
    (hp : ∀ j, InR D j → p16 D.host.E D.R.r q D.R.m 5
      (max 1 (Fintype.card (T.U j T.σ₀).Comp) * 5 ^ (8 * I2.PT.f D.host.E * D.R.r ^ 2)) ≤ min P tableLineDegreeTwo)
    (hP : 0 ≤ P) : ETEx h P (EtArch h (I2.th (E := D.host.E) q R0) tableLineDegreeTwo) := by sorry
