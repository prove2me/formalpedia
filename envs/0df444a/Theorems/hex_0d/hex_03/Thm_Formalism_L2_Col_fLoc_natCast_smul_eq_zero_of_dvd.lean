-- Prove2me | Theorems.hex_0d.hex_03.Thm_Formalism_L2_Col_fLoc_natCast_smul_eq_zero_of_dvd
-- name    : Formalism.L2.Col.fLoc_natCast_smul_eq_zero_of_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:46:13.506287+00:00
-- url     : https://prove2.me/theorems/0d03d42b-a68a-5789-96ee-44612c64c7d9
-- title:
--   Col: f Loc nat Cast smul eq zero of dvd
-- statement:
--   The Col construction uses the f Loc nat Cast smul eq zero of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLocF.lean#L38-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLocF.lean#L38-L51

import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h

theorem Formalism.L2.Col.fLoc_natCast_smul_eq_zero_of_dvd (T : ℕ) (hT : π ∣ (T : 𝓞 E)) (x : baseDualV hc n ST v) :
    fLoc hc n ST v ((T : Formalism.BasicNotions.intV E v) • x) = 0 := by sorry
