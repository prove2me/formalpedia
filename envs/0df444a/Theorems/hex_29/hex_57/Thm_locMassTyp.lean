-- Prove2me | Theorems.hex_29.hex_57.Thm_locMassTyp
-- name    : locMassTyp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:12:34.67262+00:00
-- url     : https://prove2.me/theorems/2957fc40-4175-5944-a46b-c8e21b70680d
-- title:
--   loc Mass Typ: loc Mass Typ
-- statement:
--   The loc Mass Typ construction uses the loc Mass Typ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/LocMassTyp.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/LocMassTyp.lean#L7-L9

import Definitions.hex_e1.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_LocalMassTypeOfParts
import Definitions.hex_e7.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_RightInvariantCompact
import Definitions.hex_61.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_KUnip1Of
import Definitions.hex_e8.hex_b5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocMassTyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain

theorem locMassTyp {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ) (v : HeightOneSpectrum (𝓞 F)) {r : ℕ} (g : ℕ) (P P' : Frame E n r) (Λ : Set (Fin n → E)) : Formalism.L2.SG.LocVol.TypLocAt σ J ψ v g P P' Λ := by sorry
