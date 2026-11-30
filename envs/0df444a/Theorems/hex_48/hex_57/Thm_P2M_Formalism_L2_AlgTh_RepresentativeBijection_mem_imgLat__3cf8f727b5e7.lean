-- Prove2me | Theorems.hex_48.hex_57.Thm_P2M_Formalism_L2_AlgTh_RepresentativeBijection_mem_imgLat__3cf8f727b5e7
-- name    : P2M_Formalism_L2_AlgTh_RepresentativeBijection_mem_imgLat__3cf8f727b5e7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:56:02.626176+00:00
-- url     : https://prove2.me/theorems/48578d06-d8ba-5817-b0f5-bc232aa453d2
-- title:
--   P2 M Formalism L2 Alg Th Representative Bijection mem img Lat  3cf8f727b5e7: P2 M Formalism L2 Alg Th Representative Bijection mem img Lat  3cf8f727b5e7
-- statement:
--   The P2 M Formalism L2 Alg Th Representative Bijection mem img Lat  3cf8f727b5e7 construction uses the P2 M Formalism L2 Alg Th Representative Bijection mem img Lat  3cf8f727b5e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/NormPow.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/NormPow.lean#L47-L54

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.RepresentativeBijection
variable {V : Type} [AddCommGroup V]

theorem P2M_Formalism_L2_AlgTh_RepresentativeBijection_mem_imgLat__3cf8f727b5e7 [Module ℂ V] (g : V ≃ₗ[ℂ] V) (Λ : AddSubgroup V) (y : V) :
    y ∈ imgLat (g : V →ₗ[ℂ] V) Λ ↔ g.symm y ∈ Λ := by sorry

alias «Formalism».«L2».«AlgTh».«RepresentativeBijection».«mem_imgLat'» := P2M_Formalism_L2_AlgTh_RepresentativeBijection_mem_imgLat__3cf8f727b5e7
