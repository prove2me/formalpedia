-- Prove2me | solution 1 for GlobalTheory.Fam.Check.chars_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T02:35:51.403487+00:00
-- url     : https://prove2.me/submissions/baa28aee-e788-4a13-90be-e08edbc0e365

import Mathlib
import Definitions.hex_2c.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotBadPrimeBase
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_5f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingLevelsAndStepsHaarMeasuresExist
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotUnitRatioBase
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.Core.Rk.Top GlobalTheory.Core.Rk.Top.Model
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fam GlobalTheory.Fam.Check
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks]
  [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {P : LevelP R.Pg D.R.r ℂ} {u : D.what₂.Word} {g : _root_.GlobalTheory.Fam.Geo D}
namespace GlobalTheory.Fam.Check
theorem _root_.solution {t : T} {r : RowCh R P u g t} (h : r.Is) :
    (∀ j ρ hj, ((r.sBF j ρ hj).χV, (r.sBF j ρ hj).χW) = Lift.chrStep (R.toLevCh.mu t) R.eta (j + 1)) ∧
    ∀ j σ hj, ((r.sFB j σ hj).χV, (r.sFB j σ hj).χW) = Lift.chrStep (R.toLevCh.mu t) R.eta (j + 1 + 1) := by
  obtain ⟨a, ha⟩ := D.R.m_even
  refine ⟨fun j ρ hj => ?_, fun j σ hj => ?_⟩
  · have : Odd (j + 1) := ⟨a - ρ - 1, by omega⟩
    rw [(h.sBF j ρ hj).2.2.1, (h.sBF j ρ hj).2.2.2, Lift.chrStep, if_pos this]
  · have : ¬ Odd (j + 1 + 1) := Nat.not_odd_iff_even.2 ⟨a - σ - 1, by omega⟩
    rw [(h.sFB j σ hj).2.2.1, (h.sFB j σ hj).2.2.2, Lift.chrStep, if_neg this]
end GlobalTheory.Fam.Check
