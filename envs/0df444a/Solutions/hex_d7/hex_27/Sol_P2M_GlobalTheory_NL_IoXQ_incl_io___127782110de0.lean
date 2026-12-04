-- Prove2me | solution 1 for P2M_GlobalTheory_NL_IoXQ_incl_io___127782110de0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:12:16.799142+00:00
-- url     : https://prove2.me/submissions/b0c09524-3d4f-491f-b960-6086becb040b

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Theorems.hex_56.hex_8b.Thm_P2M_GlobalTheory_NL_IoXQ_ioE____c1f0fc5a854e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.IoXQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL PowerSeries
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {LL : FinExt l}
  {W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))} {s : ℕ}
  (E : EtTie W (RA LL) (RW LL) (inclR LL) (φRW LL) (fun g : ↥(GK K) => AI.gRW LL (g : GQ l))
    ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (WittVector.teichmuller l (AI.εroot s) - 1)))
namespace GlobalTheory.NL.IoXQ
theorem _root_.solution (a : AA K LL) : inclR LL (E.io (W.φA a)) = φRW LL (inclR LL (E.io a)) :=
  ((E.ioE_ext _).symm.trans (congrArg E.ioE (W.φE_ext a).symm)).trans
    ((ioE_φ' E _).trans (congrArg (φRW LL) (E.ioE_ext a)))
end GlobalTheory.NL.IoXQ
