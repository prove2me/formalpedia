-- Prove2me | Theorems.hex_17.hex_a8.Thm_Formalism_MainNotions_flipOneThree_Pf_prod_mem_Hten
-- name    : Formalism.MainNotions.flipOneThree.Pf.prod_mem_Hten
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:52:52.596312+00:00
-- url     : https://prove2.me/theorems/17a8f5c8-06a4-5f26-abaa-2bb3dfd5511f
-- title:
--   Pf: prod mem Hten
-- statement:
--   The Pf construction uses the prod mem Hten property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ProdMemHten.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ProdMemHten.lean#L35-L43

import Definitions.hex_0f.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamPolySmulRight
import Definitions.hex_00.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ProdMemHten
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {Kf : Type} [Field Kf] {n' m : ℕ}
variable {O : Type} [CommRing O] [Algebra O Kf]

theorem Formalism.MainNotions.flipOneThree.Pf.prod_mem_Hten (X : Fin n' → Fin (m + 1) → ℤ) (gs : Fin n' → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (c : Kf)
    (hc : c ≠ 0) (f : Fin n' → MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf)
    (hf : ∀ s, (c ^ (lamAt X s 0)) • f s ∈ H0 O m (lamAt X s) (colSpan O (gs s * lb_D _ 1 c))) :
    (c ^ Ar 1 X) • ∏ s, blockEmb Kf s (f s) ∈ Hten O X (famD O gs c) := by sorry
