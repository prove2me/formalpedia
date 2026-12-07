-- Prove2me | Theorems.hex_08.hex_08.Thm_GlobalTheory_CompanionTheory_BZShell_false_of_open_parts
-- name    : GlobalTheory.CompanionTheory.BZShell.false_of_open_parts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:42:00.533485+00:00
-- url     : https://prove2.me/theorems/08084d9c-156b-5c32-92c2-b228c9adc4e0
-- title:
--   BZShell: false of open parts
-- statement:
--   The BZShell construction uses the false of open parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FalseOfOpenParts.lean#L16-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FalseOfOpenParts.lean#L16-L47

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_1e.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingTwistedModulusStatement
import Definitions.hex_e0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalMirabolicInvariantPairingScalarStatement
import Definitions.hex_49.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionsEmbedCuspidalDerivativeStatement
import Definitions.hex_32.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateUnipotentPairingSchwartzStatement
import Definitions.hex_93.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingIteratedDerivativeStatement
import Definitions.hex_75.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingSegmentProductStatement
import Definitions.hex_6b.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalContragredientCentralCharacterStatement
import Definitions.hex_07.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FalseOfOpenParts
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShell

theorem GlobalTheory.CompanionTheory.BZShell.false_of_open_parts {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (d : ℕ) (hd : 0 < d) (R R' : MRep k d) (hR' : IsSmooth R'.ρ) {V V' : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [Nontrivial V]
    (X : Representation ℂ (GL (Fin d) k) V) (Y : Representation ℂ (GL (Fin d) k) V') (hX : IsSmooth X) (hY : IsSmooth Y)
    (P : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ)
    (hP : ∀ g a a', P (X g a) (Y g a') = ((dpow d (-2) g : ℂˣ) : ℂ) * P a a')
    (e : Fin d → k) (he : e ≠ 0)
    (hU : ∀ β : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ,
      (∀ g : GL (Fin d) k, (g : Matrix (Fin d) (Fin d) k).mulVec e = e → ∀ a a', β (X g a) (Y g a') =
        ((dpow d (-2) g : ℂˣ) : ℂ) * β a a') → ∃ c : ℂ, ∀ a a', β a a' = c * P a a')
    (z : GL (Fin d) k) (ϖ : k) (hz : (z : Matrix (Fin d) (Fin d) k) = ϖ • (1 : Matrix (Fin d) (Fin d) k))
    (hϖ : ValuativeRel.valuation k ϖ < 1) (hϖ0 : ϖ ≠ 0) (ω ω' : ℂ) (hω : ∀ a, X z a = ω • a) (hω' : ∀ a, Y z a = ω' • a)
    (hωω : ω * ω' = ((dpow d (-2) z : ℂˣ) : ℂ))
    (B : R.V →ₗ[ℂ] R'.V →ₗ[ℂ] ℂ) (hB : ∀ p v v', B (R.ρ p v) (R'.ρ p v') = B v v')
    (hn : ∀ v, v ≠ 0 → ∃ v', B v v' ≠ 0)
    (ι : SchF k d V →ₗ[ℂ] R.V) (hι : Function.Injective ι) (hιs : ∀ x f, ι (shiftF x f) = R.ρ (uM d x) (ι f))
    (hιg : ∀ g f, ι (actF X g f) = R.ρ (levi k d g) (ι f))
    (ι' : SchF k d V' →ₗ[ℂ] R'.V) (hιs' : ∀ x f, ι' (shiftF x f) = R'.ρ (uM d x) (ι' f))
    (hιg' : ∀ g f, ι' (actF Y g f) = R'.ρ (levi k d g) (ι' f))
    (hr : ∀ x v, R'.ρ (uM d x) v - v ∈ LinearMap.range ι') : False := by sorry
