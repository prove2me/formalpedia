-- Prove2me | Theorems.hex_1e.hex_1b.Thm_P2M_Formalism_BasicNotions_Examples__val_eq_of_split_db5577d61dae
-- name    : P2M_Formalism_BasicNotions_Examples__val_eq_of_split_db5577d61dae
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T07:01:45.748508+00:00
-- url     : https://prove2.me/theorems/1e1b5365-8aff-51f5-a7fb-c8c71e519e9d
-- title:
--   P2 M Formalism Basic Notions Examples  val eq of split db5577d61dae: P2 M Formalism Basic Notions Examples  val eq of split db5577d61dae
-- statement:
--   The P2 M Formalism Basic Notions Examples  val eq of split db5577d61dae construction uses the P2 M Formalism Basic Notions Examples  val eq of split db5577d61dae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/LocAtB.lean#L402-L457
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/LocAtB.lean#L402-L457

import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_ad.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtA
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain HeightOneSpectrum WithZero ValuativeRel Formalism.MainNotions.S.Loc
open scoped TensorProduct
variable {R : Ranks} (H : Host R)
open Ideal

theorem P2M_Formalism_BasicNotions_Examples__val_eq_of_split_db5577d61dae (p : ℕ) (hp : p.Prime)
    (h : (placesOver H.E p).ncard = Module.finrank ℚ H.E) (v : HeightOneSpectrum (𝓞 H.F))
    (hv : (p : 𝓞 H.F) ∈ v.asIdeal) : v.valuation H.F (p : H.F) = exp (-1 : ℤ) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«val_eq_of_split» := P2M_Formalism_BasicNotions_Examples__val_eq_of_split_db5577d61dae
