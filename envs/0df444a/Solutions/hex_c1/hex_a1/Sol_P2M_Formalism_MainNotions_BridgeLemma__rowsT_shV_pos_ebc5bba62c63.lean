-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rowsT_shV_pos_ebc5bba62c63
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:37:12.916143+00:00
-- url     : https://prove2.me/submissions/ae52cf17-a38b-478d-95c2-168bb74ed60e

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_bd.hex_37.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_Tr_pos_dfd416b7dd2a
import Theorems.hex_7e.hex_95.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_Gz_pos_632111dca2d9
import Theorems.hex_53.hex_73.Thm_Formalism_MainNotions_BridgeLemma_d_norm_Dmin
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
include Y
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hrd : 0 < D.host.rdE) (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0) (hrel : D.s.relevant t)
    (τ : D.what₂.Tau) (hD : DminN (Y.W τ).z (Y.W τ).z' (Y.γ t τ) D.R.rS ≠ 0) :
    0 < shV (Tr D u) (Tr D u') (Y.W τ).z (Y.W τ).z' (Y.γ t τ) := by
  have hGp := rowsT_Gz_pos Y hrd t hG hrel τ
  have h1 := d_norm_Dmin Y hrd t τ (D.R.rS + 1) le_rfl
  have h2 := d_norm_Dmin Y hrd t τ D.R.rS (Nat.le_succ _)
  have hD' : 0 < absDl D (termGramMatrix X t) D.R.rS τ := by rw [← h2]; exact norm_pos_iff.2 hD
  unfold DminN at h1 h2
  rw [dif_pos (by omega)] at h1 h2
  have h1' : ‖Formalism.QuantumDeterminants.Dmin D.R.k D.R.rS (Y.W τ).z (Y.W τ).z' (Y.γ t τ) (Fin.last (D.R.rS + 1))‖ =
      absDl D (ZhatL (X.fl t) (X.fl' t)) (D.R.rS + 1) τ := h1
  have hT := rowsT_Tr_pos D u
  have hT' := rowsT_Tr_pos D u'
  unfold shV
  apply Real.sqrt_pos.2
  unfold chV Formalism.QuantumDeterminants.zeta
  rw [norm_div, h1', h2, div_pow, div_pow, Real.sq_sqrt (mul_pos hT hT').le, sub_pos, lt_div_iff₀ (mul_pos hT hT'),
    lt_div_iff₀ (by positivity), one_mul]
  unfold Gz at hGp
  have e1 : ((Tu D u : ℕ) : ℝ) = Tr D u := rfl
  have e2 : ((Tu D u' : ℕ) : ℝ) = Tr D u' := rfl
  rw [e1, e2] at hGp
  linarith
end Formalism.MainNotions.BridgeLemma₂
