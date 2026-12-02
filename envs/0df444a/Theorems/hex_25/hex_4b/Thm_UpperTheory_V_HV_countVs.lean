-- Prove2me | Theorems.hex_25.hex_4b.Thm_UpperTheory_V_HV_countVs
-- name    : UpperTheory.V.HV.countVs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:40:35.427937+00:00
-- url     : https://prove2.me/theorems/254bc4c0-9495-5250-bb5d-85695428926b
-- title:
--   HV: count Vs
-- statement:
--   The HV construction uses the count Vs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/CountVs.lean#L86-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/CountVs.lean#L86-L171

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_4a.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ShaLeV
import Definitions.hex_2a.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PowTotientConductor
import Definitions.hex_15.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_VsField
import Definitions.hex_7a.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LossLe
import Definitions.hex_1e.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostIndex
import Definitions.hex_93.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LiftGens
import Definitions.hex_2d.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_H0LocalCardBoundedOfClsKerLeKer
import Definitions.hex_b5.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Klen
import Definitions.hex_53.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Imports
import Definitions.hex_c6.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Kmono
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_52.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CountVs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.countVs :
    GlobalTheory.Published.PoitouTateDuality → LocalFinitenessK → LocalTateDualityK → ∀ CK : ℝ, LemmaK CK → CountVs := by sorry
