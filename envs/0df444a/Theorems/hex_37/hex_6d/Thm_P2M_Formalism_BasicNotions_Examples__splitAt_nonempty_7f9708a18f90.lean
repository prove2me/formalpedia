-- Prove2me | Theorems.hex_37.hex_6d.Thm_P2M_Formalism_BasicNotions_Examples__splitAt_nonempty_7f9708a18f90
-- name    : P2M_Formalism_BasicNotions_Examples__splitAt_nonempty_7f9708a18f90
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T07:01:42.143631+00:00
-- url     : https://prove2.me/theorems/376dedc6-1bdd-583e-b908-d392f4d0cb79
-- title:
--   P2 M Formalism Basic Notions Examples  split At nonempty 7f9708a18f90: P2 M Formalism Basic Notions Examples  split At nonempty 7f9708a18f90
-- statement:
--   The P2 M Formalism Basic Notions Examples  split At nonempty 7f9708a18f90 construction uses the P2 M Formalism Basic Notions Examples  split At nonempty 7f9708a18f90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/LocAtB.lean#L98-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/LocAtB.lean#L98-L155

import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_ad.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtA
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain HeightOneSpectrum WithZero ValuativeRel Formalism.MainNotions.S.Loc
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (sig : E →ₐ[F] E) (hsig : ∀ x, sig (sig x) = x) (h2 : Module.finrank F E = 2)
  (v : HeightOneSpectrum (𝓞 F))

theorem P2M_Formalism_BasicNotions_Examples__splitAt_nonempty_7f9708a18f90 (φ : E →ₐ[F] v.adicCompletion F) (b : E) (hb0 : b ≠ 0) (hb : sig b = -b)
    (hv : v.valuation F ((resChar v : ℕ) : F) = exp (-1 : ℤ)) :
    Nonempty (SplitAt (locAtC sig hsig h2 v).Fp (locAtC sig hsig h2 v).Ep (locAtC sig hsig h2 v).cj
      (resChar v)) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«splitAt_nonempty» := P2M_Formalism_BasicNotions_Examples__splitAt_nonempty_7f9708a18f90
