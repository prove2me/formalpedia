-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZCore.exists_bilin_eventual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:51:55.648207+00:00
-- url     : https://prove2.me/submissions/42edc558-b4d6-4b34-a817-8c9d6ae7f20d

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_b8.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClopenCoset
import Definitions.hex_3a.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZpowMulVec
import Definitions.hex_00.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeScalingLawsStatement
import Definitions.hex_df.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairingLatticeRefinementCardStatement
import Definitions.hex_0d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenStandardLatticeStabilizerStatement
import Definitions.hex_4c.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrbitGLNearOneStatement
import Definitions.hex_48.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaximumPrincipleLatticeFunctionsStatement
import Definitions.hex_cc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionLatticeIndicatorSumStatement
import Definitions.hex_43.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingTwistedModulus
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair GlobalTheory.CompanionTheory.BZCore
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZCore
namespace GlobalTheory.CompanionTheory.BZCore
theorem _root_.solution {V V' ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (l : Filter ι) [l.NeBot] (G : V → V' → ι → ℂ)
    (h1 : ∀ a b a' i, G (a + b) a' i = G a a' i + G b a' i)
    (h2 : ∀ a a' b' i, G a (a' + b') i = G a a' i + G a b' i)
    (h3 : ∀ (t : ℂ) a a' i, G (t • a) a' i = t * G a a' i)
    (h4 : ∀ (t : ℂ) a a' i, G a (t • a') i = t * G a a' i)
    (H : ∀ a a', ∃ v : ℂ, ∀ᶠ i in l, G a a' i = v) :
    ∃ β : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ, ∀ a a', ∀ᶠ i in l, G a a' i = β a a' := by
  choose v hv using H
  have f1 : ∀ a b a', v (a + b) a' = v a a' + v b a' := by
    intro a b a'
    obtain ⟨i, e1, e2, e3⟩ := ((hv (a + b) a').and ((hv a a').and (hv b a'))).exists
    rw [← e1, ← e2, ← e3, h1]
  have f2 : ∀ (t : ℂ) a a', v (t • a) a' = t • v a a' := by
    intro t a a'
    obtain ⟨i, e1, e2⟩ := ((hv (t • a) a').and (hv a a')).exists
    rw [← e1, ← e2, h3, smul_eq_mul]
  have f3 : ∀ a a' b', v a (a' + b') = v a a' + v a b' := by
    intro a a' b'
    obtain ⟨i, e1, e2, e3⟩ := ((hv a (a' + b')).and ((hv a a').and (hv a b'))).exists
    rw [← e1, ← e2, ← e3, h2]
  have f4 : ∀ (t : ℂ) a a', v a (t • a') = t • v a a' := by
    intro t a a'
    obtain ⟨i, e1, e2⟩ := ((hv a (t • a')).and (hv a a')).exists
    rw [← e1, ← e2, h4, smul_eq_mul]
  exact ⟨LinearMap.mk₂ ℂ v f1 f2 f3 f4, fun a a' => hv a a'⟩
end GlobalTheory.CompanionTheory.BZCore
