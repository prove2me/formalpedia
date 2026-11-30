-- Prove2me | Theorems.hex_29.hex_1c.Thm_P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_lpMinor__4388f1e36404
-- name    : P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_lpMinor__4388f1e36404
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:59:27.95831+00:00
-- url     : https://prove2.me/theorems/291c706b-4726-586b-869c-7dc60f265743
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map lp Minor  4388f1e36404: P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map lp Minor  4388f1e36404
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map lp Minor  4388f1e36404 construction uses the P2 M Formalism L2 Pairing Index Bounds Ent Bidet Pairing map lp Minor  4388f1e36404 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L403-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L403-L409

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing
variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

theorem P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_lpMinor__4388f1e36404 {r n : ℕ} (s : ℕ) (hr : s ≤ r) (hn : s ≤ n) :
    map f (lpMinor A s hr hn) = lpMinor B s hr hn := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Ent».«BidetPairing».«map_lpMinor'» := P2M_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_map_lpMinor__4388f1e36404
