-- Prove2me | Theorems.hex_1d.hex_f9.Thm_GlobalTheory_Port_mem_crdLat_iff
-- name    : GlobalTheory.Port.mem_crdLat_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T22:49:45.492518+00:00
-- url     : https://prove2.me/theorems/1df9c832-a444-5749-bffc-368a42a9bc5a
-- title:
--   Port: mem crd Lat iff
-- statement:
--   The Port construction uses the mem crd Lat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/BaseLatticeSelfDualOfLocalEq.lean#L165-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/BaseLatticeSelfDualOfLocalEq.lean#L165-L171

import Mathlib
import Definitions.hex_c3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MemberChainFormsLevelPrimeEqMember
import Definitions.hex_2d.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitIntPI
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_7f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BaseLatticeSelfDualOfLocalEq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.Port.mem_crdLat_iff (i : ℕ) (hi : i ≤ D.R.m) (x : Fin (D.sp.X i).rank → D.host.E) :
    x ∈ Formalism.L2.Herm.crdLat (D.sp.X i) (D.sp.X i).L0 ↔ reV (rankN D i hi) D.host.E x ∈ selfDualLatticeCoords D i hi := by sorry
