-- Prove2me | Theorems.hex_19.hex_e0.Thm_GlobalTheory_TwU_LawAll_subBG_block
-- name    : GlobalTheory.TwU.LawAll.subBG_block
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:43:00.116354+00:00
-- url     : https://prove2.me/theorems/19e0bae2-3fab-57e0-9571-fbec24732663
-- title:
--   Law All: sub BG block
-- statement:
--   The Law All construction uses the sub BG block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L335-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L335-L357

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_f6.hex_1c.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_rank_eq
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LawAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [Fact p.Prime] {D : D7}

theorem GlobalTheory.TwU.LawAll.subBG_block {X : Sys p} (E : CEmb X.G) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau) (fd : FData X D) (j : ℕ)
    (La : X.Lt j) (La' : X.Lt (j + 1)) (v : X.Pl) (s : Fin (X.G.P.n' v)) (a a' : Fin (NN X.G.P.m X.t j))
    (b b' : Fin (NN X.G.P.m X.t (j + 1))) :
    subBG E pos fd j La La' (kapOf X pos j ⟨v, (s, a, b)⟩) (kapOf X pos j ⟨v, (s, a', b')⟩) =
      if IsOddPos s then
        ((fd.frM j La v).map (twG X E v s)) (Fin.cast (rank_eq X j).symm a) (Fin.cast (rank_eq X j).symm a') *
          (((fd.frM (j + 1) La' v)⁻¹).map (twG X E v s)) (Fin.cast (rank_eq X (j + 1)).symm b') (Fin.cast (rank_eq X (j + 1)).symm b)
      else
        ((fd.frM (j + 1) La' v).map (twG X E v s)) (Fin.cast (rank_eq X (j + 1)).symm b) (Fin.cast (rank_eq X (j + 1)).symm b') *
          (((fd.frM j La v)⁻¹).map (twG X E v s)) (Fin.cast (rank_eq X j).symm a') (Fin.cast (rank_eq X j).symm a) := by sorry
