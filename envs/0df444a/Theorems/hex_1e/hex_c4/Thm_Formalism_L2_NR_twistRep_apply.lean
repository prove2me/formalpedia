-- Prove2me | Theorems.hex_1e.hex_c4.Thm_Formalism_L2_NR_twistRep_apply
-- name    : Formalism.L2.NR.twistRep_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:37:00.725889+00:00
-- url     : https://prove2.me/theorems/1ec4d55b-b1cf-5aeb-a3a2-79118a180708
-- title:
--   NR: twist Rep apply
-- statement:
--   The NR construction uses the twist Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RhoDefs.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RhoDefs.lean#L111-L113

import Definitions.hex_28.hex_19.Def_Formalism_LocalToGlobal_GaloisLevelStructure_NGalTied
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e8.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RhoDefs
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
open Formalism.BasicNotions Formalism.ConjugateSelfDual NumberField IsDedekindDomain Polynomial
open Formalism Formalism.L2 Formalism.L2.NR

theorem Formalism.L2.NR.twistRep_apply {Γ K : Type} [Group Γ] [CommRing K] {n : ℕ} (ρ : Γ →* GL (Fin n) K) (χ : Γ →* Kˣ) (g : Γ) :
    ((twistRep ρ χ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      algebraMap K (Matrix (Fin n) (Fin n) K) (χ g : K) * (ρ g : Matrix (Fin n) (Fin n) K) := by sorry
