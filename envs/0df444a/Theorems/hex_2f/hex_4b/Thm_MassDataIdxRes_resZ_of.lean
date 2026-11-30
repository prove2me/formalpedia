-- Prove2me | Theorems.hex_2f.hex_4b.Thm_MassDataIdxRes_resZ_of
-- name    : MassDataIdxRes.resZ_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:51:57.674636+00:00
-- url     : https://prove2.me/theorems/2f4b215a-a497-5b6c-b708-ab6d6167c2ff
-- title:
--   Mass Data Idx Res: res Z of
-- statement:
--   The Mass Data Idx Res construction uses the res Z of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ValNatCastOf.lean#L35-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ValNatCastOf.lean#L35-L53

import Mathlib
import Definitions.hex_da.hex_a0.Def_ReciprocityTheory_ResidueCardinality_ArtinOntoB
import Definitions.hex_c9.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfSplit
import Definitions.hex_2f.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ValNatCastOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxRes
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem MassDataIdxRes.resZ_of (g : ℕ) [hgp : Fact g.Prime] (hcard : Nat.card (𝓞 F ⧸ v.asIdeal) = g)
    (hg1 : (g : 𝓞 F) ∈ v.asIdeal) (hg2 : (g : 𝓞 F) ∉ v.asIdeal ^ 2) :
    ∃ π : v.adicCompletionIntegers F →+* ZMod g, Function.Surjective π ∧
      RingHom.ker π = Ideal.span {((g : ℕ) : v.adicCompletionIntegers F)} := by sorry
