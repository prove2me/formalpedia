-- Prove2me | Theorems.hex_32.hex_80.Thm_UpperTheory_V_X_dir
-- name    : UpperTheory.V.X.dir
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:15:37.552412+00:00
-- url     : https://prove2.me/theorems/32809bdf-8b6a-55ce-ad9c-900142bbed20
-- title:
--   X: dir
-- statement:
--   The X construction uses the dir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/DirGPowOne.lean#L23-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/DirGPowOne.lean#L23-L68

import Definitions.hex_32.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDefs
import Definitions.hex_6a.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_EtaKer
import Definitions.hex_4c.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostNumber
import Definitions.hex_12.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CongrFacts
import Definitions.hex_b1.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcOmDir
import Definitions.hex_7e.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDirData
import Definitions.hex_c9.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDirVal
import Definitions.hex_05.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_Th1Facts
import Definitions.hex_0d.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_DirGPowOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.X

theorem UpperTheory.V.X.dir :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (c : Coef l) (N : ℕ) [NeZero N] (e : ℕ) (ψ : DirichletCharacter c.O N) (o₁ : ℕ), UnitaryThreeInertia.HostData l e ψ o₁ → ∀ q : ℕ, UnitaryThreeInertia.XData l ψ q → ∃ (d f n : ℕ) (_ : NeZero (f * 2 ^ n)) (φ : DirichletCharacter c.O f) (ξ : DirichletCharacter c.O (2 ^ n)), XData l d φ ξ ∧ ∀ g : G ℚ Ω, (redChar Ω (residue c.O) (prodX φ ξ) g : ResidueField c.O) = residue c.O (Chr.Psi l e (Chr.dirG ℚ Ω ψ) g : c.O) ^ 2 * ((UnitaryThreeInertia.eta4 Ω g : ℤ) : ResidueField c.O) := by sorry
