-- Prove2me | Theorems.hex_43.hex_09.Thm_GlobalTheory_SuppLocal_supp_iff
-- name    : GlobalTheory.SuppLocal.supp_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:50:36.231154+00:00
-- url     : https://prove2.me/theorems/43097bd3-cd67-5427-9b68-72ea1dfba38c
-- title:
--   Supp Local: supp iff
-- statement:
--   The Supp Local construction uses the supp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar.lean#L50-L61

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.SuppLocal
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable [NumberField E] [StarRing E] (hc : CMData F E) (V : HSpace E)

theorem GlobalTheory.SuppLocal.supp_iff {v : HeightOneSpectrum (𝓞 F)} {e : AF F ⊗[F] E} (he : IsIdemOf E v e)
    (g : HA (AF F) hc.sig V.gram) :
    Supp hc V e g ↔ IsFin hc V g ∧ ∀ w, w ≠ v → locMat hc V w g = 1 := by sorry
