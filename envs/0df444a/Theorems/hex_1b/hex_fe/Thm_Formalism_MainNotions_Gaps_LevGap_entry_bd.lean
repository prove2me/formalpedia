-- Prove2me | Theorems.hex_1b.hex_fe.Thm_Formalism_MainNotions_Gaps_LevGap_entry_bd
-- name    : Formalism.MainNotions.Gaps.LevGap.entry_bd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:59:40.211252+00:00
-- url     : https://prove2.me/theorems/1bfe6929-dca6-5627-8087-9823151f47a0
-- title:
--   Lev Gap: entry bd
-- statement:
--   The Lev Gap construction uses the entry bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapTop.lean#L302-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapTop.lean#L302-L317

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
variable {R : Type} [CommRing R] [Algebra F R] (O : Subring R)
variable [NumberField F]
variable {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.Gaps.LevGap.entry_bd (hO : ∀ t : 𝓞 F, algebraMap F R (algebraMap (𝓞 F) F t) ∈ O)
    {ι : Type} (b : Module.Basis ι F E) {m : ℕ} (β : Fin m → 𝓞 E)
    (hβ : Submodule.span ℤ (Set.range β) = ⊤) (N1 : F)
    (hN1 : ∀ j l, ∃ t : 𝓞 F, algebraMap (𝓞 F) F t = N1 * b.repr (algebraMap (𝓞 E) E (β j)) l)
    (Λ : Submodule (𝓞 E) (n → E)) (N N' : ℕ)
    (h1 : ∀ j, (N : E) • (Pi.single j 1 : n → E) ∈ Λ)
    (h2 : ∀ x ∈ Λ, ∀ i, (N' : E) * x i ∈ intOE E) (g : GL n (E ⊗[F] R))
    (hg : g ∈ stabGL (latS (F := F) R (tensInt (F := F) R (intOE E) O) Λ)) (i j : n) (l : ι) :
    algebraMap F R (N1 * N' * N) * crd R b l ((g : Matrix n n (E ⊗[F] R)) i j) ∈ O := by sorry
