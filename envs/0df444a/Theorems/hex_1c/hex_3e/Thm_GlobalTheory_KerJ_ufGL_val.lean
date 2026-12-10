-- Prove2me | Theorems.hex_1c.hex_3e.Thm_GlobalTheory_KerJ_ufGL_val
-- name    : GlobalTheory.KerJ.ufGL_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T14:02:08.883487+00:00
-- url     : https://prove2.me/theorems/1c3eaca0-3837-5e06-b5f6-a8ac56ea740e
-- title:
--   Ker J: uf GL val
-- statement:
--   The Ker J construction uses the uf GL val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EvGLawOfFixedCol.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EvGLawOfFixedCol.lean#L25-L28

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_ce.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FormsPin
import Definitions.hex_2f.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EvGLawOfFixedCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker MvPolynomial
open GlobalTheory GlobalTheory.KerJ

theorem GlobalTheory.KerJ.ufGL_val {E : Type} [Field E] [StarRing E] {n : ℕ} (γ : UF E n) :
    ((ufGL E n γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = LinearMap.toMatrix' γ.1.toLinearMap := by sorry
