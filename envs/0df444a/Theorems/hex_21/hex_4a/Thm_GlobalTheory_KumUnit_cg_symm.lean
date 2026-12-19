-- Prove2me | Theorems.hex_21.hex_4a.Thm_GlobalTheory_KumUnit_cg_symm
-- name    : GlobalTheory.KumUnit.cg_symm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:58:42.639769+00:00
-- url     : https://prove2.me/theorems/214ad78b-29a5-59b9-afb7-616affe2517d
-- title:
--   Kum Unit: cg symm
-- statement:
--   The Kum Unit construction uses the cg symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApplyProdInv.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApplyProdInv.lean#L28-L30

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyProdInv
import Theorems.hex_cc.hex_4d.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_symm
import Theorems.hex_48.hex_e8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_cg_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries
open GlobalTheory GlobalTheory.KumUnit
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.KumUnit.cg_symm {m : ℕ} {x y : Qbar l} (h : Cg m x y) : Cg m y x := by sorry
