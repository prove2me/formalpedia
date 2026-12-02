-- Prove2me | Theorems.hex_08.hex_e2.Thm_GlobalTheory_EtaProdCompare_isTorusAt
-- name    : GlobalTheory.EtaProdCompare.isTorusAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:19:10.745266+00:00
-- url     : https://prove2.me/theorems/08e2ab83-f46d-583b-b1dc-9fe95fa2773b
-- title:
--   Eta Prod Compare: is Torus At
-- statement:
--   The Eta Prod Compare construction uses the is Torus At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/EtaProductOfTorusBound.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/EtaProductOfTorusBound.lean#L40-L40

import Mathlib
import Definitions.hex_8b.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArchPf
import Definitions.hex_7b.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_EtaleProductPrimes
import Definitions.hex_07.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ParOfTraceOne
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PhiNeOne
import Definitions.hex_7e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EtaProductOfTorusBound
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaProdCompare
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EtaleProductPrimes GlobalTheory.TorusFrameRigid
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {s : (Fin 1 → Vsp X.dim) → ℂ} {r1 i : ℕ} {y : ℝ}
variable {Y : PT E} {ψ : Vsp X.dim ≃ₗ[ℝ] Vsp Y.dim}
variable [IsCMField E] {r : ℕ} {Z : FD.Data E r} {x : FD.Frame Z.Ψ r}

theorem GlobalTheory.EtaProdCompare.isTorusAt (A : TorusAt Z x) : IsTorusAt Z x A.T := by sorry
