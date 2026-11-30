-- Prove2me | Theorems.hex_20.hex_a7.Thm_Formalism_MainNotions_flipOneThree_Pf_tnDelta_on
-- name    : Formalism.MainNotions.flipOneThree.Pf.tnDelta_on
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:04:43.43093+00:00
-- url     : https://prove2.me/theorems/20a71211-1bd7-5486-a636-1f4468075389
-- title:
--   Pf: tn Delta on
-- statement:
--   The Pf construction uses the tn Delta on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/Tensor.lean#L270-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/Tensor.lean#L270-L293

import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_dc.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial
open TensorProduct
variable {Kf : Type} [Field Kf] {n' m : ℕ} (TT : Finset (Fin n'))

theorem Formalism.MainNotions.flipOneThree.Pf.tnDelta_on (lam1 : Fin n' → Fin (m + 1) → ℤ) (hDom : IsDominant lam1)
    (φ : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf →ₐ[Kf]
      MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf ⊗[Kf] MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf)
    (h : ∀ s, lamAt lam1 s = 0 ∨ ∀ f, tnDelta (Kf := Kf) (m := m) TT (blockEmb Kf s f) = φ (blockEmb Kf s f))
    (P : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) (hP : P ∈ Vsp Kf lam1) :
    tnDelta (Kf := Kf) (m := m) TT P = φ P := by sorry
