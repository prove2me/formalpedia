-- Prove2me | solution 1 for Formalism.L2.Ker.cstC_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T03:57:46.913509+00:00
-- url     : https://prove2.me/submissions/61dee026-09f3-475c-baaf-39aa4288f959

import Mathlib
import Definitions.hex_f6.hex_ad.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_GlobTied
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_71.hex_eb.Def_Formalism_LocalToGlobal_Columns_ChainOneP
import Definitions.hex_56.hex_43.Def_Formalism_LocalToGlobal_Columns_ExistsYOfOfMemYbSet
import Definitions.hex_10.hex_c5.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_XiEquivOf
import Theorems.hex_81.hex_0b.Thm_Formalism_L2_Col_ciCst_ok
import Theorems.hex_ca.hex_aa.Thm_Formalism_L2_Ker_bad_primes_over_g_trivial_tuple


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ) (Gc : ChGlob X R.m)
namespace Formalism.L2.Ker
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (hPr : Pr.Ok) (hCh : Ch.Ok) (h4 : ∀ w ∈ Pr.vGs, qOf w % 4 = 1) : (cstC Ch sel S Gc n).Ok :=
  have h := ciCst_ok hPr hCh (SB := rowSG Pr sel (mu0 X.F X.E X.K S)) (fun P hP => bad_primes_over_g_trivial_tuple sel S ⟨P, hP⟩)
    (fun P hP => h4 P (bad_primes_over_g_trivial_tuple sel S ⟨P, hP⟩)) (mq := ciMuq Gc (chr0 X S))
  { psi_add := h.psi_add
    psi_int := h.psi_int
    psi_ne := h.psi_ne
    D_pos := h.D_pos
    sq_sq := h.sq_sq
    M_pos := h.M_pos
    M_le_A := hn
    M_le_B := hn
    B_pos := hn }
end Formalism.L2.Ker
