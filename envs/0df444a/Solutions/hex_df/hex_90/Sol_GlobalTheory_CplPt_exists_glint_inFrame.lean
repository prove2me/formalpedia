-- Prove2me | solution 1 for GlobalTheory.CplPt.exists_glint_inFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:03:59.843245+00:00
-- url     : https://prove2.me/submissions/0d8e112d-481d-46b8-a7c6-54b12b40a4c1

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatAdXMulLev
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_b2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiAtCongInvariant
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_af.hex_79.Thm_Formalism_L2_Ker_U_eq
import Theorems.hex_a8.hex_01.Thm_Formalism_PairingDivisionLocalBalance_GeV_int
import Theorems.hex_68.hex_0d.Thm_GlobalTheory_DatumLaw_IsMul_int
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open GlobalTheory.TopStep Formalism.L2.Forms Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.CplPt
open Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CplPt
theorem _root_.solution : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ (hj : t.m2 + 1 ≤ D.R.m) (β' : (St (t.m2 + 1) hj).Ch)
    (κ' : ((St (t.m2 + 1) hj).K β').lev.U) (P : SB t μ),
    ∃ g : GLint t.X.E (D.R.N (t.m2 + 1)) P.1, InFrame t.seam (A.fb (t.m2 + 1) hj β') (t.cst μ).D P κ'.1 g.1) := by
  intro D L hT Gi Gl Kc Y cX ex t u μ St A dtU a _ hTie hj β' κ' P
  obtain ⟨hLe, -, -⟩ := hTie.levCpl β'
  have hv : IsOver (HeightOneSpectrum.under (𝓞 D.host.F) (seamP t.seam P.1)) (seamP t.seam P.1) := by
    unfold IsOver
    rw [HeightOneSpectrum.under_asIdeal]
  have hU := (((St (t.m2 + 1) hj).K β').lev.U_eq κ'.1).1 κ'.2
  obtain ⟨g, z, ⟨hmid, -⟩, hin⟩ := hLe P _ hv κ'.1 hU.1 (hU.2 _)
  have hpr := (exists_midLev_iff t.Ch t.sel (t.tup μ) (t.cst μ) (t.m2 + 1) P _ g).1 ⟨z, hmid⟩
  exact ⟨⟨g, (t.idx_ok μ).int (t.m2 + 1) _ P hpr⟩, hin⟩
end GlobalTheory.CplPt
