-- Prove2me | solution 2 for GlobalTheory.WeilSchrodingerSkew.herm_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:45:08.856714+00:00
-- url     : https://prove2.me/submissions/20bb3cc0-6b62-4eb0-8488-e71a302b8bee

import Mathlib
import Definitions.hex_f2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramHspOf
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondeg
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNegTraceZeroInvHermitianUnimodular
import Theorems.hex_16.hex_aa.Thm_GlobalTheory_WeilSchrodingerSkew_herm_eq
import Theorems.hex_20.hex_7f.Thm_GlobalTheory_WeilSchrodingerSkew_form_eq
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.WeilSchrodingerSkew
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
variable (D : D7) {k : ℕ}
namespace GlobalTheory.WeilSchrodingerSkew
theorem _root_.solution (c : D.host.E) (J : Matrix (Fin k) (Fin k) D.host.E) (x y : Fin k → D.host.E) :
    ReciprocityTheory.ChartRestriction.G.FD.herm (c • J) x y = c * GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form D.sp.cm.sig J x y := by
  rw [herm_eq, form_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
end GlobalTheory.WeilSchrodingerSkew
