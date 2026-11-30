-- Prove2me | Theorems.hex_1c.hex_c6.Thm_P2M_GlobalTheory_RedLocConst_mem_span_smul_top__efb7ff55c95c
-- name    : P2M_GlobalTheory_RedLocConst_mem_span_smul_top__efb7ff55c95c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:28:02.325603+00:00
-- url     : https://prove2.me/theorems/1cc60324-4545-428e-88c0-4543d4c84ecb
-- title:
--   P2 M Global Theory Red Loc Const mem span smul top  efb7ff55c95c: P2 M Global Theory Red Loc Const mem span smul top  efb7ff55c95c
-- statement:
--   The P2 M Global Theory Red Loc Const mem span smul top  efb7ff55c95c construction uses the P2 M Global Theory Red Loc Const mem span smul top  efb7ff55c95c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeReductionModPowMemLocConstCocycles.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeReductionModPowMemLocConstCocycles.lean#L13-L20

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_55.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoLMk
import Definitions.hex_54.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeReductionModPowMemLocConstCocycles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.RedLocConst

theorem P2M_GlobalTheory_RedLocConst_mem_span_smul_top__efb7ff55c95c {G : Type} [Group G] {LL : Type} [Field LL] {O : Type} [CommRing O]
    [Algebra O LL] {V : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    {ρ : Representation LL G V} (L : Lattice (O := O) ρ) (a : O) (x : ↥L.T) :
    x ∈ (Ideal.span {a} • ⊤ : Submodule O ↥L.T) ↔ ∃ y : ↥L.T, x = a • y := by sorry

alias «GlobalTheory».«RedLocConst».«mem_span_smul_top'» := P2M_GlobalTheory_RedLocConst_mem_span_smul_top__efb7ff55c95c
