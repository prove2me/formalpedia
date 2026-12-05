-- Prove2me | solution 1 for GlobalTheory.Mem.Top.V4.Model.mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:19:49.745159+00:00
-- url     : https://prove2.me/submissions/437c2df5-580f-4d2e-a887-88efce9ec1df

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsMuIsRamified
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
import Definitions.hex_6e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsParametersOver
import Definitions.hex_2c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulMemOfSpan
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FourMulRootLt
import Definitions.hex_e4.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsStagesClauses
import Theorems.hex_81.hex_09.Thm_GlobalTheory_Mem_Top_TwFin_tw_fin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.V4 GlobalTheory.Mem.Top.V4.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
theorem solution {X : Stages} {f : Fr X.B.toPre} {T : TwDat X.B} {Wt : Set X.B.places.Pl} {xi : X.C.Tup → HChar X.B.host.E}
    (h : MuIsW X f T Wt xi) (w : X.B.places.Pl) : w ∈ Wt ↔ X.W.muAt w ≠ X.C.mu0 := by
  refine ⟨fun hw he => ?_, fun hw => by_contra fun hn => hw (h.off w hn)⟩
  have h1 := h.tw w
  rw [← h.on w hw, he, h.mu0] at h1
  exact (TwFin.tw_fin X.B f T).2.1 w h1.symm
