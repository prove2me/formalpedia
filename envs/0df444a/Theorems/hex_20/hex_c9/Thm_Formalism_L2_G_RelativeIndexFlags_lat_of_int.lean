-- Prove2me | Theorems.hex_20.hex_c9.Thm_Formalism_L2_G_RelativeIndexFlags_lat_of_int
-- name    : Formalism.L2.G.RelativeIndexFlags.lat_of_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:31:55.035224+00:00
-- url     : https://prove2.me/theorems/20c9fc2a-45ce-5446-88a1-f7d775fe26fc
-- title:
--   Relative Index Flags: lat of int
-- statement:
--   The Relative Index Flags construction uses the lat of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/GramInvIntV.lean#L166-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/GramInvIntV.lean#L166-L196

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
variable {p : ℕ} {G : GAtP p} (A : LocAt F E n G)

theorem Formalism.L2.G.RelativeIndexFlags.lat_of_int (hW : LocInt A) (i : G.comp) (g : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v)) (γ B' : GL (Fin n) E)
    (z : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
    (hpt : A.IsPt i g (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * z)) (v : Fin G.P.nV)
    (h1 : ∀ a b, (((bc (A.phE v) B')⁻¹ * bc (A.ph v) (bc (prV (E := E) (A.pl v).1) z) * bc (A.phE v) A.B :
      GL (Fin n) ((A.pl v).1.adicCompletion F)) : Matrix (Fin n) (Fin n) _) a b ∈ (A.pl v).1.adicCompletionIntegers F)
    (h2 : ∀ a b, (((bc (A.phE v) A.B)⁻¹ * (bc (A.ph v) (bc (prV (E := E) (A.pl v).1) z))⁻¹ * bc (A.phE v) B' :
      GL (Fin n) ((A.pl v).1.adicCompletion F)) : Matrix (Fin n) (Fin n) _) a b ∈ (A.pl v).1.adicCompletionIntegers F) :
    colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)) =
      colSpan (G.P.W v) (((castGL A.rk (G.P.Qq v)).symm (bc (A.iw v) (A.B⁻¹ * γ * B')) : GL (Fin (G.P.m + 1)) (G.P.Qq v)) :
        Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)) := by sorry
