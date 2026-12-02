-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_11
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:37.189151+00:00
-- url     : https://prove2.me/submissions/6a629e39-be6d-469b-97a8-1073ad9bc4e0

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    (gramCertificates 11).pUpper = 3 / 5 := rfl
end Besicovitch
