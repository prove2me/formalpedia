-- Prove2me | solution 1 for GlobalTheory.ShFam.exists_isDatOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:49:22.521097+00:00
-- url     : https://prove2.me/submissions/9bb9b3f7-7c67-42f5-9e3a-1405ac636d2d

import Mathlib
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_82.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmulMemBase
import Theorems.hex_23.hex_36.Thm_GlobalTheory_ShFam_DatOf_exists_tauEmb
import Theorems.hex_0e.hex_96.Thm_GlobalTheory_ShFam_DatOf_exists_datum
import Theorems.hex_d2.hex_83.Thm_GlobalTheory_CM_CyclotomicTwentyEight_exists_datum
import Theorems.hex_3a.hex_61.Thm_GlobalTheory_CM_LatModel_exists_datum
import Theorems.hex_00.hex_22.Thm_GlobalTheory_CM_SelfDualDatum_exists_datum
import Theorems.hex_35.hex_23.Thm_GlobalTheory_KeyKa_ConnFamTest_exists_datum
import Theorems.hex_1e.hex_58.Thm_GlobalTheory_PeriodDatum_exists_datum
import Theorems.hex_b0.hex_f4.Thm_GlobalTheory_PrincipalDatum_exists_datum
import Theorems.hex_b9.hex_92.Thm_GlobalTheory_ShFam_Amb_exists_datum
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
attribute [local semireducible] _root_.GlobalTheory.ShFam.DatOf.coord

namespace GlobalTheory.ShFam
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (w : Formalism.L2.Geo.Dat D (Lv A)),
    ∃ Dw : Datum A.H, IsDatOf w.S Dw ∧ Dw.p = w.j ∧ Dw.p + Dw.q = w.N := by
  intro D A w
  have hle : w.j ≤ w.N := w.j_le
  obtain ⟨Dw, h, hp, hq⟩ := DatOf.exists_datum D A w.S w.j (w.N - w.j) w.sigOK
    (fun τ hτ => by
      obtain ⟨t, rfl⟩ := DatOf.exists_tauEmb D hτ
      exact w.hsig t)
    (by show w.N = _; omega)
  exact ⟨Dw, h, hp, by omega⟩
end GlobalTheory.ShFam
