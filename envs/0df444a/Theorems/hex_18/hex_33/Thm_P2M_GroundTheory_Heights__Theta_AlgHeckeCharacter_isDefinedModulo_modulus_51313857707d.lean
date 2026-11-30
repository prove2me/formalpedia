-- Prove2me | Theorems.hex_18.hex_33.Thm_P2M_GroundTheory_Heights__Theta_AlgHeckeCharacter_isDefinedModulo_modulus_51313857707d
-- name    : P2M_GroundTheory_Heights__Theta_AlgHeckeCharacter_isDefinedModulo_modulus_51313857707d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T17:58:30.115955+00:00
-- url     : https://prove2.me/theorems/1833c5fa-7656-5808-a6e6-cc05c9382683
-- title:
--   P2 M Ground Theory Heights  Theta Alg Hecke Character is Defined Modulo modulus 51313857707d: P2 M Ground Theory Heights  Theta Alg Hecke Character is Defined Modulo modulus 51313857707d
-- statement:
--   The P2 M Ground Theory Heights  Theta Alg Hecke Character is Defined Modulo modulus 51313857707d construction uses the P2 M Ground Theory Heights  Theta Alg Hecke Character is Defined Modulo modulus 51313857707d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AlgebraicHecke/Characters.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AlgebraicHecke/Characters.lean#L66-L67

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_df.hex_67.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_UnitLevels_KrCharsStatements
import Definitions.hex_e4.hex_27.Def_GroundTheory_HeightsAndTheta_Theta_AlgebraicHecke_Characters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open NumberField NumberField.InfinitePlace IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  ComplexConjugate WithZero
open GroundTheory.Global
open scoped nonZeroDivisors
variable (E : Type*) [Field E] [NumberField E]
variable (LL : Type*) [Field LL] (ι : LL →+* ℂ)
open GroundTheory.Heights₂.Theta.AlgHeckeCharacter
variable {E LL ι} (ch : AlgHeckeCharacter E LL ι)

theorem P2M_GroundTheory_Heights__Theta_AlgHeckeCharacter_isDefinedModulo_modulus_51313857707d : ch.IsDefinedModulo ch.modulus := by sorry

alias «GroundTheory».«Heights₂».«Theta».«AlgHeckeCharacter».«isDefinedModulo_modulus» := P2M_GroundTheory_Heights__Theta_AlgHeckeCharacter_isDefinedModulo_modulus_51313857707d
