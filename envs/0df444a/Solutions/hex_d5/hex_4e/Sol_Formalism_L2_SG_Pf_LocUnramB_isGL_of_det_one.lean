-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramB.isGL_of_det_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:57:44.422489+00:00
-- url     : https://prove2.me/submissions/336ab0ef-1468-4e46-aa7a-5fe59d607b4b

import Mathlib
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_83.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBCut
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Theorems.hex_98.hex_5c.Thm_Formalism_MainNotions_LocalModelPeriodLattices_isInt_inv_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramB
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups MeasureTheory
open Classical
variable {B : Type} [CommRing B] (R : Subring B) {n : ℕ}
namespace Formalism.L2.SG.Pf.LocUnramB
theorem _root_.solution {A : Matrix (Fin n) (Fin n) B} (h : ∀ i j, A i j ∈ R) (hd : A.det = 1) : IsGL R A :=
  ⟨h, A⁻¹, fun i j => Formalism.MainNotions.LocalModelPeriodLattices.isInt_inv_of R A h 1 R.one_mem (by rw [hd, mul_one]) i j,
    Matrix.mul_nonsing_inv _ (by rw [hd]; exact isUnit_one)⟩
end Formalism.L2.SG.Pf.LocUnramB
