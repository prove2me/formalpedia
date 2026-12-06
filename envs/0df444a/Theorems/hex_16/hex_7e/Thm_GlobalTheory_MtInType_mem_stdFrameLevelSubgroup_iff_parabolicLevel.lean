-- Prove2me | Theorems.hex_16.hex_7e.Thm_GlobalTheory_MtInType_mem_stdFrameLevelSubgroup_iff_parabolicLevel
-- name    : GlobalTheory.MtInType.mem_stdFrameLevelSubgroup_iff_parabolicLevel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:30:54.506735+00:00
-- url     : https://prove2.me/theorems/167e8a3a-bfa5-56be-bd6e-2b2358ecae18
-- title:
--   Mt In Type: mem std Frame Level Subgroup iff parabolic Level
-- statement:
--   The Mt In Type construction uses the mem std Frame Level Subgroup iff parabolic Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteLevelFormsIffStdGroupTypeSpace.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteLevelFormsIffStdGroupTypeSpace.lean#L35-L42

import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_61.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRationalGLOfUnitaryGroupGramUnitGram
import Definitions.hex_fa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdFrameLevelSubgroupBoundedOpenHyperspecialStatement
import Definitions.hex_31.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteLevelFormsIffStdGroupTypeSpace
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MtInType
variable {D : D7}
variable {V : HSp D} (hr : D.R.r ≤ V.rank) (Pg Q : Finset (Pl D.host.E)) (chi xi : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ)

theorem GlobalTheory.MtInType.mem_stdFrameLevelSubgroup_iff_parabolicLevel (LP : LevelP Pg D.R.r ℂ) (g : Formalism.AUTREP.GAf D.host.E V.rank) :
    g ∈ stdJ (datV D V.rank hr Pg Q LP chi xi) ↔
      km D V.rank g ∈ parLev D.sp.cm (1 : Matrix (Fin V.rank) (Fin V.rank) D.host.E) 1
        (flagL (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi)) ∧
      rTup 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi) (km D V.rank g) ∈ LP.H := by sorry
