-- Prove2me | Theorems.hex_45.hex_53.Thm_GlobalTheory_Mem_Col2_HAt_exists_int_isDia
-- name    : GlobalTheory.Mem.Col2.HAt.exists_int_isDia
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:45:56.254588+00:00
-- url     : https://prove2.me/theorems/45538143-44a5-5732-b210-4a9f0360aa9c
-- title:
--   HAt: exists int is Dia
-- statement:
--   The HAt construction uses the exists int is Dia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDiamondElementsStepLevels.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDiamondElementsStepLevels.lean#L10-L17

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_43.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiamondElementsStepLevels
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.HAt Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.HAt

theorem GlobalTheory.Mem.Col2.HAt.exists_int_isDia {D : D7} {u : D.what₂.Word} (A : AtTTied u) (v : (D.mem u).A.vT) (a : ((D.mem u).A.Fv v)ˣ) :
    ∃ k : ℤ, (k : (D.mem u).A.Fv v) = a ∧
      ∀ {n f : ℕ} {J : Matrix (Fin n) (Fin n) D.host.E} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))}
        (S : StepLevel D.host.F D.host.E (sigD D) J (D.mem u).A.T f bad), ∃ δ, IsDia S (A.eV v).1 (A.eV v).2 k δ := by sorry
