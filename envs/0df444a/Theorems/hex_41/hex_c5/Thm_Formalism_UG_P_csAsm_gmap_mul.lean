-- Prove2me | Theorems.hex_41.hex_c5.Thm_Formalism_UG_P_csAsm_gmap_mul
-- name    : Formalism.UG.P.csAsm_gmap_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:22:18.438038+00:00
-- url     : https://prove2.me/theorems/41c58e28-31cf-4e6e-8ae3-f43b9817ce10
-- title:
--   P: cs Asm gmap mul
-- statement:
--   The P construction uses the cs Asm gmap mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/CsAsmHformSmulRight.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/CsAsmHformSmulRight.lean#L19-L27

import Definitions.hex_7e.hex_41.Def_Formalism_SatakeDualWeyl_DefsCS
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_d9.hex_c8.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsAsmHformSmulRight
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
open Formalism Formalism.UG Formalism.UG.P
open Formalism.UG Formalism.UG.CS

theorem Formalism.UG.P.csAsm_gmap_mul {R K V : Type*} [CommRing R] [Field K] [StarRing K] [Algebra R K]
    [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] (a b : V ≃ₗ[K] V)
    (L : Submodule R V) :
    Formalism.HermitianLatticesTheory.gmap (a * b) L = Formalism.HermitianLatticesTheory.gmap a (Formalism.HermitianLatticesTheory.gmap b L) := by sorry
