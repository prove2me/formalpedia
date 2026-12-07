-- Prove2me | Theorems.hex_25.hex_44.Thm_UpperTheory_V_GradeZeroInterpolatingElement_irrK
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.irrK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:37:05.305497+00:00
-- url     : https://prove2.me/theorems/254422e5-87d9-5f7b-ad67-798d093feba2
-- title:
--   Grade Zero Interpolating Element: irr K
-- statement:
--   The Grade Zero Interpolating Element construction uses the irr K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/MemOfInt.lean#L223-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/MemOfInt.lean#L223-L248

import Definitions.hex_49.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicCases_SymplecticGSp4
import Definitions.hex_bd.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_FlagL
import Definitions.hex_66.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EptInt
import Definitions.hex_f7.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtInSmul
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_f1.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_IrrIff
import Definitions.hex_27.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_Clifford
import Definitions.hex_af.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CyclotomicInertiaSpan_IneSpan
import Definitions.hex_ea.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_SplittingFieldIsoQuadratic
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_56.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_MemOfInt
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory.V.GradeZeroInterpolatingElement.ResidualIrreducibilityUnramified

theorem UpperTheory.V.GradeZeroInterpolatingElement.irrK :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ r, D.EPt r → Irr r → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsCMField K) (_ : Algebra K Ω) (_ : IsScalarTower ℚ K Ω) (_ : IsAlgClosure K Ω), Module.finrank ℚ K = 2 ∧ Af.IsIrr ((r.toHomUnits.comp (AlgEquiv.restrictScalarsHom ℚ : G K Ω →* G ℚ Ω)).comp (GlobalTheory.GalOfCusp.cycBar K Ω l).ker.subtype) := by sorry
