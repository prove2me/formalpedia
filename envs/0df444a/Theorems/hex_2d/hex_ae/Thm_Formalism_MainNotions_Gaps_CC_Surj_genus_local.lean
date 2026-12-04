-- Prove2me | Theorems.hex_2d.hex_ae.Thm_Formalism_MainNotions_Gaps_CC_Surj_genus_local
-- name    : Formalism.MainNotions.Gaps.CC.Surj.genus_local
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:14:27.719457+00:00
-- url     : https://prove2.me/theorems/2daea9fc-7163-54ab-a488-c943a39eb862
-- title:
--   Surj: genus local
-- statement:
--   The Surj construction uses the genus local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountSurj.lean#L386-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountSurj.lean#L386-L419

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_d9.hex_c8.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsAsmHformSmulRight
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_a8.hex_14.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerDenominator
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Surj
open Formalism.UG Formalism.UG.CS Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F

theorem Formalism.MainNotions.Gaps.CC.Surj.genus_local (σ : E →ₐ[F] E) (hσ : (σ : E →+* E) = starRingEnd E)
    (hfix : ∀ e, σ e = e → ∃ a : F, algebraMap F E a = e)
    (h : (n → E) →ₗ⋆[E] (n → E) →ₗ[E] E) (L M : Submodule (𝓞 E) (n → E))
    (hgen : Formalism.HermitianLatticesTheory.SameGenus h L M) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ γ : GL n E, γ ∈ UJ (σ : E →+* E) (gram h) ∧
      (∀ x ∈ M, ∃ d : 𝓞 F, d ∉ v.asIdeal ∧
        (algebraMap F E (d : F)) • (((γ⁻¹ : GL n E) : Matrix n n E) *ᵥ x) ∈ L) ∧
      (∀ l ∈ L, ∃ d : 𝓞 F, d ∉ v.asIdeal ∧
        (algebraMap F E (d : F)) • ((γ : Matrix n n E) *ᵥ l) ∈ M) := by sorry
