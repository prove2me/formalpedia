-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.jABddSSnStarQQ_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:24:01.747496+00:00
-- url     : https://prove2.me/submissions/f7e3ecff-13ec-4d98-8c74-d3b90a565765

import Definitions.hex_d0.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddOp
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
import Theorems.hex_65.hex_26.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_ssnStar_entry
import Theorems.hex_7c.hex_ae.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_evD_ssnStar
import Theorems.hex_e0.hex_eb.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_realC_swap
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open scoped ComplexConjugate Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn
theorem _root_.solution (hG : RealToBdd) (hR : SSnRealiser) : JABddSSnStarQQ := by
  obtain ⟨K, hK, hR⟩ := hR
  refine ⟨K, hK, ?_⟩
  intro Cc Cb hCc hCb E _ _ _ Wp Wq _ _ _ _ _ _ S T f χ ν' m₀ top A₀ hB v e L hFr hGa hQQ hL b hb
  obtain ⟨l, hl, rfl⟩ := hb
  have hPl : Q.IsPlace (D.parOf S v) (T v).base.z (T v).base.z' (T v).base.π (T v).base.π' :=
    (hB.1.2.2.2.1.2 v).2.2.2.1
  obtain ⟨c, ca, hc⟩ := hR Cc Cb hCc hCb E Wp Wq S T f χ ν' m₀ top A₀ hB v e hFr hGa hQQ l
    (Finset.mem_Icc.2 (Set.mem_Icc.1 hl))
  exact hG E Wp Wq S T v hPl e Cb ca c _ _ hFr (realC_swap hc) fun ρ π =>
    ⟨cjD (D.parOf S v) (ssnB (D.parOf S v) l π ρ), ssnStar_entry (D.parOf S v) hL l ρ π,
      fun q => evD_ssnStar (D.parOf S v) l ρ π q⟩
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn
