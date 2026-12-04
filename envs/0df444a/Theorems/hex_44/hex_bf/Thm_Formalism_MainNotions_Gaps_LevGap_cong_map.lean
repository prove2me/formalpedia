-- Prove2me | Theorems.hex_44.hex_bf.Thm_Formalism_MainNotions_Gaps_LevGap_cong_map
-- name    : Formalism.MainNotions.Gaps.LevGap.cong_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:01:00.35238+00:00
-- url     : https://prove2.me/theorems/44bf21e4-546d-5744-bcb3-68ad3a104da9
-- title:
--   Lev Gap: cong map
-- statement:
--   The Lev Gap construction uses the cong map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapTop.lean#L656-L667
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapTop.lean#L656-L667

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
open Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
variable (v : HeightOneSpectrum (𝓞 F))

theorem Formalism.MainNotions.Gaps.LevGap.cong_map (Λ : Submodule (𝓞 E) (n → E)) (N : ℕ)
    (hN : ∀ j, (N : E) • (Pi.single j 1 : n → E) ∈ Λ) (hint : ∀ x ∈ Λ, ∀ i, x i ∈ intOE E)
    (g : GL n (E ⊗[F] v.adicCompletion F)) (hg : CongAt v N g)
    {y : n → E ⊗[F] v.adicCompletion F}
    (hy : y ∈ latS (F := F) (v.adicCompletion F) (intV E v) Λ) :
    (g : Matrix n n (E ⊗[F] v.adicCompletion F)) *ᵥ y ∈
      latS (F := F) (v.adicCompletion F) (intV E v) Λ := by sorry
