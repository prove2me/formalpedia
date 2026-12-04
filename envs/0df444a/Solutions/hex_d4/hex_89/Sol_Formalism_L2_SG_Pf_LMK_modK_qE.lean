-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LMK.modK_qE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:00:51.14162+00:00
-- url     : https://prove2.me/submissions/5a91f709-4186-460d-808c-16fe52964e92

import Mathlib
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKSN
import Theorems.hex_1d.hex_65.Thm_Formalism_L2_SG_Pf_LMK_modK_natUnit
import Theorems.hex_f7.hex_c2.Thm_P2M_Formalism_L2_SG_Pf_LMK__E_nat_42686b6c556e
import Theorems.hex_cc.hex_dd.Thm_Formalism_MainNotions_BridgeLemma_gpart_mul_oth
import Theorems.hex_8d.hex_1a.Thm_Formalism_MainNotions_BridgeLemma_gpart_ne_zero
import Theorems.hex_98.hex_eb.Thm_Formalism_MainNotions_BridgeLemma_natFp_ne_zero
import Theorems.hex_89.hex_70.Thm_Formalism_MainNotions_BridgeLemma_oth_ne_zero
import Theorems.hex_72.hex_ab.Thm_Formalism_MainNotions_BridgeLemma_oth_not_dvd
import Theorems.hex_12.hex_0b.Thm_Formalism_MainNotions_BridgeLemma_qE_eq
import Theorems.hex_9f.hex_4c.Thm_Formalism_MainNotions_LocalModelPeriodLattices_datum_of_OK
import Theorems.hex_e3.hex_7e.Thm_P2M_Formalism_FourierDecayAlt_P_A5x5_modK_mul__b5e25af6776b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LMK
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LMK
theorem _root_.solution {δ : ∀ p : PlF D, (D.s.atP p).Fp} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
    (hA : ∀ p, Agree δ M p) (p : PlF D) :
    A5.modK (M p).R (qE p) = A5.modK (M p).R ((D.s.atP p).ιE ((Lat.gS D : ℕ) : D.host.E)) := by
  have := Formalism.MainNotions.LocalModelPeriodLattices.top_of_OK (M p) (hA p).1
  have hd := Formalism.MainNotions.LocalModelPeriodLattices.datum_of_OK (M p) (hA p).1
  have hg : ((Formalism.MainNotions.S.LocalSplitGroups.gpart p : ℕ) : (D.s.atP p).Fp) ≠ 0 :=
    Formalism.MainNotions.BridgeLemma.natFp_ne_zero p _ (Formalism.MainNotions.BridgeLemma.gpart_ne_zero p)
  have ho : ((Formalism.MainNotions.BridgeLemma.oth p : ℕ) : (D.s.atP p).Fp) ≠ 0 :=
    Formalism.MainNotions.BridgeLemma.natFp_ne_zero p _ (Formalism.MainNotions.BridgeLemma.oth_ne_zero p)
  rw [Formalism.MainNotions.BridgeLemma.qE_eq, ιE_nat, ← Formalism.MainNotions.BridgeLemma.gpart_mul_oth p, Nat.cast_mul, map_mul,
    Formalism.FourierDecayAlt.P.A5x5.modK_mul' hd ((isUnit_iff_ne_zero.2 hg).map _) ((isUnit_iff_ne_zero.2 ho).map _),
    modK_natUnit hA p _ (Formalism.MainNotions.BridgeLemma.oth_not_dvd p), mul_one]
end Formalism.L2.SG.Pf.LMK
