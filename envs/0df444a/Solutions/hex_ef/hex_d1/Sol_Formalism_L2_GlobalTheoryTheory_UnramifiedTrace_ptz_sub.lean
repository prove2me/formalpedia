-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.ptz_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:18:26.692074+00:00
-- url     : https://prove2.me/submissions/b2b15457-0f51-4803-b01e-4a81bda4dcbb

import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfParts
import Definitions.hex_bb.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnkLkLocP
import Definitions.hex_54.hex_66.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUPt0FOfVals
import Theorems.hex_d6.hex_e7.Thm_Formalism_L2_Forms_Forms0_dn
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
theorem _root_.solution (T : Forms0 D u) {v : (D.mem u).A.vT} {c : (D.mem u).C.cls 0}
    {g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c)}
    {γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _))}
    (z z' : ↥(Ld D u 0 (Nat.zero_le _) ((D.fm u).dn 0 v c g))) {y y' : (D.fm u).lk 0 v c}
    (s s' : 𝓞 D.host.E) (hz : s • (γ.1.1 *ᵥ z.1) ∈ Lk T.atT 0 (Nat.zero_le _) v c)
    (hz' : s' • (γ.1.1 *ᵥ z'.1) ∈ Lk T.atT 0 (Nat.zero_le _) v c)
    (hy : T.lv0.prk v c ⟨_, hz⟩ = T.atT.res v s • y) (hy' : T.lv0.prk v c ⟨_, hz'⟩ = T.atT.res v s' • y') :
    ∃ w : ↥(Lk T.atT 0 (Nat.zero_le _) v c), w.1 = (s * s') • (γ.1.1 *ᵥ (z.1 - z'.1)) ∧
      T.lv0.prk v c w = (T.atT.res v s * T.atT.res v s') • (y - y') := by
  refine ⟨s' • ⟨_, hz⟩ - s • ⟨_, hz'⟩, ?_, ?_⟩
  · show s' • (s • (γ.1.1 *ᵥ z.1)) - s • (s' • (γ.1.1 *ᵥ z'.1)) = _
    rw [Matrix.mulVec_sub, smul_sub, smul_smul, smul_smul, mul_comm s' s]
  · rw [map_sub, T.lv0.prk_smul, T.lv0.prk_smul, hy, hy', smul_smul, smul_smul, smul_sub,
      mul_comm (T.atT.res v s') _]
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
