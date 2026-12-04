-- Prove2me | Theorems.hex_2f.hex_b4.Thm_GlobalTheory_GO_spEntry_top
-- name    : GlobalTheory.GO.spEntry_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:16:40.472047+00:00
-- url     : https://prove2.me/theorems/2fb4511f-68f1-5484-a85a-382a6fc9088c
-- title:
--   GO: sp Entry top
-- statement:
--   The GO construction uses the sp Entry top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SpKerColToEqColCpl.lean#L168-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SpKerColToEqColCpl.lean#L168-L168

import Mathlib
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_2f.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SpKerColToEqColCpl
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
variable {K : Type} [Field K] [NumberField K] [StarRing K]
attribute [instance] MemOn.grpG MemOn.actD
variable (F : ℕ → GFam K) (n m : ℕ) (C : MemOn (F (n + 1))) (T : MemOn (F m))
variable {F n m C T}
variable (kk : KerFam F) (k1 : ∀ al : (F n).β, ClsKer ((F n).mem al) C.gsd) (k2 : ClsKer C.gsd T.gsd)

theorem GlobalTheory.GO.spEntry_top (e : m = n + 1 + 1) (h : n + 1 = n + 1) (h' : m = m) : spEntry kk k1 k2 (n + 1) m e (.cpl h) (.top h') = k2 := by sorry
