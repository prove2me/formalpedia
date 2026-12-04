-- Prove2me | Theorems.hex_21.hex_d9.Thm_P2M_Formalism_L2_G_RelativeIndexFlags_fst_mulVec__2a8591e62d69
-- name    : P2M_Formalism_L2_G_RelativeIndexFlags_fst_mulVec__2a8591e62d69
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:01:30.095466+00:00
-- url     : https://prove2.me/theorems/21d9ee96-4ccf-51ad-99b1-120e05370f25
-- title:
--   P2 M Formalism L2 G Relative Index Flags fst mul Vec  2a8591e62d69: P2 M Formalism L2 G Relative Index Flags fst mul Vec  2a8591e62d69
-- statement:
--   The P2 M Formalism L2 G Relative Index Flags fst mul Vec  2a8591e62d69 construction uses the P2 M Formalism L2 G Relative Index Flags fst mul Vec  2a8591e62d69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/GramInvIntV.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/GramInvIntV.lean#L28-L33

import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_f7.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_GramInvIntV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))
  (φ : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
  (halg : ∀ a : v.adicCompletion F, φ ((1 : E) ⊗ₜ[F] a) = (a, a))

theorem P2M_Formalism_L2_G_RelativeIndexFlags_fst_mulVec__2a8591e62d69 (M : GL (Fin n) (E ⊗[F] v.adicCompletion F)) (x : Fin n → E ⊗[F] v.adicCompletion F) :
    (fun a => (φ (((M : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) *ᵥ x) a)).1) =
      ((bc (piF v φ) M : GL (Fin n) (v.adicCompletion F)) : Matrix (Fin n) (Fin n) (v.adicCompletion F)) *ᵥ
        (fun a => (φ (x a)).1) := by sorry

alias «Formalism».«L2».«G».«RelativeIndexFlags».«fst_mulVec'» := P2M_Formalism_L2_G_RelativeIndexFlags_fst_mulVec__2a8591e62d69
