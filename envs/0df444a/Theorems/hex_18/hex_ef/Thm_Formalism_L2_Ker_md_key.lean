-- Prove2me | Theorems.hex_18.hex_ef.Thm_Formalism_L2_Ker_md_key
-- name    : Formalism.L2.Ker.md_key
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:49:48.579774+00:00
-- url     : https://prove2.me/theorems/18effc68-1afa-5840-8da7-076c000d6560
-- title:
--   Ker: md key
-- statement:
--   The Ker construction uses the md key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures.lean#L65-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures.lean#L65-L72

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
import Definitions.hex_7b.hex_e1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistComponentsCompatibleSystem
import Definitions.hex_bb.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistValueAtUniformizer
import Definitions.hex_60.hex_57.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_XiProd
import Definitions.hex_f1.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HeckeCharacterCompatibleSystem
import Definitions.hex_ab.hex_cb.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MlZFacSupport
import Definitions.hex_b7.hex_86.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HilbertNinetyNormOne
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_5d.hex_87.Def_Formalism_LocalToGlobal_Columns_DetChrJoint
import Definitions.hex_13.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields}

theorem Formalism.L2.Ker.md_key (hX : X.Ok) {A : Type} [CommGroup A] {lam : HeightOneSpectrum (𝓞 X.F) → X.Eˣ →* A} {Rm : Set (HeightOneSpectrum (𝓞 X.F))}
    (hL : LocSys lam Rm) {v : HeightOneSpectrum (𝓞 X.F)} {P : HeightOneSpectrum (𝓞 X.E)} (hPv : P.asIdeal.under (𝓞 X.F) = v.asIdeal)
    (hne : conjPrime₂ P ≠ P) (x w c : X.Eˣ) (n : ℤ) (hw : OneAt (conjPrime₂ P) (w : X.E)) (hc : OneAt (conjPrime₂ P) (c : X.E))
    (h : OneAt P ((w : X.E) ^ n * (c : X.E) / ((x : X.E) / star (x : X.E)))) : lam v x = lam v w ^ n * lam v c := by sorry
