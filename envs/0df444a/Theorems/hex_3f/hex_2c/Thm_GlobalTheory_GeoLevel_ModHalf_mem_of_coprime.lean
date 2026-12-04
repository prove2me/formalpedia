-- Prove2me | Theorems.hex_3f.hex_2c.Thm_GlobalTheory_GeoLevel_ModHalf_mem_of_coprime
-- name    : GlobalTheory.GeoLevel.ModHalf.mem_of_coprime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:17:37.085642+00:00
-- url     : https://prove2.me/theorems/3f2cb6b5-7e8b-5a0c-8b82-5d00c55a0fbe
-- title:
--   Mod Half: mem of coprime
-- statement:
--   The Mod Half construction uses the mem of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedLatticeMapExists.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedLatticeMapExists.lean#L17-L24

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_ed.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLiftExistsStatement
import Definitions.hex_7b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelLiftFiniteCongruenceStatement
import Definitions.hex_c0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingComponentUniqueFrameUniqueArithmeticGroup
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_69.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedLatticeMapExists
import Theorems.hex_b6.hex_78.Thm_GlobalTheory_SW_Base_mem_of_coprime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts GlobalTheory.GeoLevel
open GlobalTheory.Member (FinCong IotaOK)
open GlobalTheory.LevelCusp (IsMatch)
open GlobalTheory.Dict (castFr)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel GlobalTheory.GeoLevel.ModHalf

theorem GlobalTheory.GeoLevel.ModHalf.mem_of_coprime {R A : Type} [CommRing R] [AddCommGroup A] [Module R A] {I J : Ideal R} (h : I ⊔ J = ⊤)
    (f : A →ₗ[R] A) (hf : ∀ a ∈ J • (⊤ : Submodule R A), f a ∈ I • (⊤ : Submodule R A)) (a : A) :
    f a ∈ I • (⊤ : Submodule R A) := by sorry
