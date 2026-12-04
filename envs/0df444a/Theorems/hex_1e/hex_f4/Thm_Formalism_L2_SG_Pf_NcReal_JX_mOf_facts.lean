-- Prove2me | Theorems.hex_1e.hex_f4.Thm_Formalism_L2_SG_Pf_NcReal_JX_mOf_facts
-- name    : Formalism.L2.SG.Pf.NcReal.JX.mOf_facts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:37:36.318125+00:00
-- url     : https://prove2.me/theorems/1ef48693-37c6-5946-bd8f-159926903b5d
-- title:
--   JX: m Of facts
-- statement:
--   The JX construction uses the m Of facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXKL.lean#L22-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXKL.lean#L22-L80

import Mathlib
import Definitions.hex_cc.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKS
import Definitions.hex_5f.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
  Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.Pf.NcReal.JX.mOf_facts {n r k : ℕ} (hn : n = 2 * r + k + 1) (ε : Fin n → Bool) (e f : Fin r → Fin n → ℂ)
    (w : Fin k → Fin n → ℂ) (z : Fin n → ℂ) {T : ℝ} (hT : 0 < T)
    (hee : ∀ a b, hJ ε (e a) (e b) = 0) (hff : ∀ a b, hJ ε (f a) (f b) = 0)
    (hef : ∀ a b, hJ ε (e a) (f b) = if a = b then 1 else 0)
    (hww : ∀ a b, hJ ε (w a) (w b) = if a = b then 1 else 0)
    (hew : ∀ c a, hJ ε (e c) (w a) = 0) (hfw : ∀ c a, hJ ε (f c) (w a) = 0)
    (hez : ∀ a, hJ ε (e a) z = 0) (hfz : ∀ a, hJ ε (f a) z = 0) (hzz : hJ ε z z = -(T : ℂ))
    (hzw : ∀ a, hJ ε z (w a) = 0) :
    (∀ g g' : Formalism.REAL.UJ ε, mOf hn ε e f w (z0v T z) (g * g') =
      mOf hn ε e f w (z0v T z) g * mOf hn ε e f w (z0v T z) g') ∧
    (∀ g : Formalism.REAL.UJ ε, g ∈ NLoc ε e z → mOf hn ε e f w (z0v T z) g ∈ Nset k r) ∧
    (∀ (g : Formalism.REAL.UJ ε) (b a : Fin r), hJ ε (f b) (uMat g *ᵥ e a) = mOf hn ε e f w (z0v T z) g (eI k r b) (eI k r a)) ∧
    (∀ (g : Formalism.REAL.UJ ε) (b : Fin r) (j : Fin k),
      hJ ε (f b) (uMat g *ᵥ w j) = mOf hn ε e f w (z0v T z) g (eI k r b) (wI k r (Fin.castSucc j))) ∧
    (∀ (g : Formalism.REAL.UJ ε) (b : Fin r),
      hJ ε (f b) (uMat g *ᵥ z) = ((Real.sqrt T : ℝ) : ℂ) * mOf hn ε e f w (z0v T z) g (eI k r b) (wI k r (Fin.last k))) ∧
    (∀ g : Formalism.REAL.UJ ε, g ∈ NLoc ε e z → mL ε e f g = WlocSk.NB.mof (mOf hn ε e f w (z0v T z) g)) := by sorry
