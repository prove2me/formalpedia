-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.SyS_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:54:01.460683+00:00
-- url     : https://prove2.me/submissions/4df4384e-59af-4911-8193-6b4424c9c877

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Theorems.hex_74.hex_0d.Thm_Formalism_MainNotions_G_symbolGeneratorData_Sy_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
local notation "PP" => MvPolynomial (TV n' k) (KK O)
variable {w Fr Q g}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution {a b : PP} (ha : a ∈ SyS w Fr Q g) (hb : b ∈ SyS w Fr Q g) : a * b ∈ SyS w Fr Q g := by
  have h := AddSubmonoid.mul_mem_mul ha hb
  unfold SyS at h
  rw [AddSubmonoid.closure_mul_closure] at h
  refine AddSubmonoid.closure_mono ?_ h
  rintro _ ⟨x, ⟨o1, h1⟩, y, ⟨o2, h2⟩, rfl⟩
  exact ⟨o1 + o2, Sy_mul h1 h2⟩
end Formalism.MainNotions.G.symbolGeneratorData
