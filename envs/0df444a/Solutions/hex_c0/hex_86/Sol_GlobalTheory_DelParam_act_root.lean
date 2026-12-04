-- Prove2me | solution 1 for GlobalTheory.DelParam.act_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:40:25.019616+00:00
-- url     : https://prove2.me/submissions/0c2f652e-4b77-40dd-bf16-b6e4fedac151

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeAndInvariantsGen
import Definitions.hex_1c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValOfPowAssociated
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_48.hex_97.Thm_GlobalTheory_TorsionCard_red_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.CycFr GlobalTheory.WachTie GlobalTheory.TorsionCard
open GlobalTheory GlobalTheory.DelParam
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.DelParam
theorem _root_.solution (P : LocPrime l) (K LL : FinExt l) {n : ℕ}
    (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) n) (χ : W.Gam →* ℤ_[l]ˣ)
    (hχ : ∀ g, algebraMap ℤ_[l] ↥(OL LL) (χ g : ℤ_[l]) = (W.χΓ g : ↥(OL LL))) (g : ↥(GK K))
    (z : Om l) (hz : z ^ l = 1) : (g : GQ l) z = z ^ resid W χ (W.resΓ g) := by
  obtain ⟨a, ha, hga⟩ := P.χQ_cyc g 1 z (by rwa [pow_one])
  have hr := W.χΓ_res g
  rw [P.PD_χ, ← hχ] at hr
  have h1 : ((χ (W.resΓ g) : ℤ_[l]) : ℚ_[l]) = (P.χQ g : ℚ_[l]) :=
    (algebraMap ℚ_[l] ↥LL.1).injective hr
  have h2 : (χ (W.resΓ g) : ℤ_[l]) - a ∈ RingHom.ker (PadicInt.toZMod (p := l)) := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, ← pow_one (l : ℤ_[l]),
      ← PadicInt.norm_le_pow_iff_mem_span_pow]
    rw [← h1] at ha
    exact ha
  rw [RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at h2
  rw [hga, resid, red_val, h2, ZMod.val_natCast, ← pow_eq_pow_mod _ hz]
end GlobalTheory.DelParam
